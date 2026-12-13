/-
  Aperanton/OneSidedRatesWindowNoBudgetUnboundedCold4D.lean -- (UNB) AND THE FINISH LINE FROM THE
  ONE-SIDED RATES OF THE GRAM SLICES ABOVE THE STRONG WINDOW, AT ONE SIDE PER COLD COUPLING, IN
  THE WINDOW FORM, WITH NO HALF-TIME BUDGET (RW1 TO RW4).

  The page: the pair-tensor page (s4/pinbox/PAIR_TENSOR_2026-12-05.md of the nullcone folder),
  section 29 (staked before the first compile of this module).  Step 1.0 of the plan of record.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either: RW1 to RW4 are welds.

  WHY.  OS5 of `OneSidedRayleighRatesUnboundedCold4D` (root 798) carries the one-sided rates to
  (UNB) with a budget of the truncated defect at the half time inside its hypothesis.  RNB2 of
  `RungFromOneSidedRatesNoBudget4D` gives the rung from the rates alone.  This module puts that
  rung into the window form of the gain (`ColdGainOn`) and into the finish line (`CFP1`), so that
  the statement standing in the place of (UNB) is ONE named statement about the rates of the
  levels and nothing else: `OneSidedRatesWindowHyp`.

    RW1 `cold_next_of_oneSided_rates`: the rung, in the letters of a carrier.
    RW2 `OneSidedRatesWindowHyp`, `coldGainOn_of_oneSidedRatesWindow`.
    RW3 `unboundedCold_of_oneSidedRatesWindow_above_strong_window`.
    RW4 the finish line: `CFP1` with (UNB) from RW3.

  WHAT THIS IS NOT.  No rate is proved on any lattice at any coupling, here or in any module of
  the library.  RW3 has no converse here: the hypothesis may be stronger than (UNB).
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.RungFromOneSidedRatesNoBudget4D
import Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
import Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D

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
open Aperanton.TraceRung
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RungFromOneSidedRatesNoBudget4D

/-! ## Part 1. RW1: the rung in the letters of a carrier -/

/-- **RW1 (`cold_next_of_oneSided_rates`).** A box of the side `N ≥ 3` under `aW 4` at the
    coupling `b > 0`, and the one-sided rates of the slice of that side at every coupling of
    `[b, b + δ]` at every large truncation, with `2 γ δ ≤ 1`, give a cold box of the side `2 N`
    at `b + δ`.  No bound at the half time is asked. -/
theorem cold_next_of_oneSided_rates (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b δ γ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hγδ : 2 * (γ * δ) ≤ 1) (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (hA : swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4)
    (hrates : ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc b (b + δ),
      GramSliceOneSidedRates G (slice4 N) C.rep β K γ) :
    swapDefect4D G C.wilsonPlaq (b + δ) (2 * N) ≤ 1 / 80 :=
  swapDefect4D_rung_of_oneSided_rates_no_budget G C.rep hb hδ hγδ N hN
    (le_trans hA aW_four_le) hrates

/-- **RW1b (`gramSliceOneSidedRates_mono`).** The constant of the one-sided rates may be raised:
    every gap `log (top / level)` is nonnegative.  So in `OneSidedRatesWindowHyp` below the
    constant may be taken to be `1 / (2 δ)`: the statement has ONE free number per window. -/
theorem gramSliceOneSidedRates_mono (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) {γ γ' : ℝ} (hγ : γ ≤ γ') (h : GramSliceOneSidedRates G M R β K γ) :
    GramSliceOneSidedRates G M R β K γ' := by
  obtain ⟨i₀, htop, hdn⟩ := h
  refine ⟨i₀, htop, fun i hi ↦ le_trans (hdn i hi) ?_⟩
  have hmem := hi
  unfold gramExcitedPosModes excitedPosModes at hmem
  have hpos : 0 < gramEig G M R β K i := (Finset.mem_filter.mp hmem).2
  have hlog : 0 ≤ Real.log (gramTopEig G M R β K / gramEig G M R β K i) :=
    Real.log_nonneg ((one_le_div hpos).mpr (gramEig_le_top G M R β K i))
  exact mul_le_mul_of_nonneg_right hγ hlog

/-! ## Part 2. RW2, RW3: the window form and (UNB) -/

/-- **The statement that stands in the place of (UNB) (`OneSidedRatesWindowHyp`).** For every
    bound `B` there are a step `δ > 0` and a constant `γ` with `2 γ δ ≤ 1` such that every cold
    coupling `b` with `β₁ ≤ b ≤ B` has ONE side `N ≥ 3` whose box is under `aW 4` and on whose
    slice `(4 N)³` the one-sided rates with the constant `γ` hold at every coupling of
    `[b, b + δ]`, at every large truncation.  NOT PROVED for any carrier. -/
def OneSidedRatesWindowHyp (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β₁ : ℝ) : Prop :=
  ∀ B : ℝ, ∃ δ γ : ℝ, 0 < δ ∧ 2 * (γ * δ) ≤ 1 ∧ ∀ b : ℝ, β₁ ≤ b → b ≤ B →
    ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
    ∃ N : ℕ, ∃ _ : NeZero N, 3 ≤ N ∧ swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 ∧
      ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc b (b + δ),
        GramSliceOneSidedRates G (slice4 N) C.rep β K γ

/-- **RW2 (`coldGainOn_of_oneSidedRatesWindow`).** The window form of the rates above a positive
    coupling `β₁` gives the window form of the gain there. -/
theorem coldGainOn_of_oneSidedRatesWindow (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (h : OneSidedRatesWindowHyp G C β₁) :
    ColdGainOn (swapDefect4D G C.wilsonPlaq) β₁ := by
  intro B
  obtain ⟨δ, γ, hδ, hγδ, hwin⟩ := h B
  refine ⟨δ, hδ, fun b hb hbB hc ↦ ?_⟩
  obtain ⟨N, hNZ, hN, hA, hK⟩ := hwin b hb hbB hc
  exact ⟨b + δ, le_rfl, 2 * N, Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne N)),
    cold_next_of_oneSided_rates G C (lt_of_lt_of_le hβ₁ hb) hδ.le hγδ N hN hA hK⟩

/-- **RW3 (`unboundedCold_of_oneSidedRatesWindow_above_strong_window`).** (UNB) from the window
    form of the one-sided rates above the coupling `1 / (430 d)`: one side per cold coupling,
    the step and the constant may depend on the window, and NO bound at the half time. -/
theorem unboundedCold_of_oneSidedRatesWindow_above_strong_window (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (h : OneSidedRatesWindowHyp G C (1 / (430 * (d : ℝ)))) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hd : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  exact unboundedCold_of_coldGainOn
    (coldGainOn_of_oneSidedRatesWindow G C (by positivity) h) le_rfl
    (coldCoupling_strong_window G C)

/-! ## Part 3. RW4: the finish line from the one-sided rates, with no budget -/

/-- **RW4.** `CFP1` with (UNB) from the window form of the one-sided rates above the strong
    window (RW3).  The three hypotheses of the finish line then read: the rates
    (`OneSidedRatesWindowHyp`), the bundle `SAF4a`, and the Layer-3B form at the lattice limits.
    None of the three is proved. -/
theorem
    clayCompleteCorrelator_of_ratesWindow_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀],
        OneSidedRatesWindowHyp G L.carrier (1 / (430 * (L.repDim : ℝ))) →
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
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ hrates hfg h3B ↦ ?_⟩
  exact h F_faith hℓ
    (unboundedCold_of_oneSidedRatesWindow_above_strong_window G L.carrier hrates) hfg h3B

end

end Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D
