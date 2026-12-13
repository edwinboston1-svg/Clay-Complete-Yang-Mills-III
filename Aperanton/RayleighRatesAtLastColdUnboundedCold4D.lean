/-
  Aperanton/RayleighRatesAtLastColdUnboundedCold4D.lean -- THE WELD OF THE LEVELS' RATES TO (UNB)
  AND TO THE FINISH LINE: FROM THE TWO-SIDED RELATIVE RATES OF THE LEVELS OF THE TRUNCATED GRAM
  SLICES AT THE LAST COLD COUPLINGS, A STEP OF THE DEFECT, (UNB), AND THE CLAY-COMPLETE STATEMENT
  ON THE CORRELATORS (WITH THE TWO OTHER HYPOTHESES OF `CFP1`); THE COMPLETED-SQUARE CERTIFICATES
  ON THE LEVELS WITH POSITIVE EIGENVALUE GIVE THE RATES (RL1 TO RL4).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DO (staked before this module, commit aa95b53aa5; RL3 restated on the levels with
  positive eigenvalue by a dated addition, commit 70e95b50d5).  2026-12-05.

  What was on file (`GramSliceTraceDerivativeAndRayleighSlope4D`, GSTR1 to GSTR4): the Gram slice
  of a truncation is differentiable in the coupling; the derivative of the truncated defect in the
  eigen-data at one coupling; the named hypothesis `GramSliceRayleighRates`; the stretch over an
  interval (`GSTR3c`); the limit of the truncations (`GSTR3d`); a rung (`GSTR3e`).  No theorem
  took `GramSliceRayleighRates` to (UNB) or to the finish line.  This module does.

    RL1 `swapDefect4D_step_of_eventually_rayleigh_stretch`: `GSTR3d` between the bars `1/78` and
        `1/75` on ONE side: a box of side `2N` with defect at most `1/80` at `β₀`, and the rates on
        `[β₀, β₁]` at every large truncation with `S_max (β₁ - β₀) ≤ 1/1950`, give defect at most
        `1/75` at `β₁` on the same side.
    RL2 `unboundedCold_of_rayleighRates_at_lastCold`: (UNB) from `RayleighRatesAtLastColdHyp`
        (RL1 at the last cold couplings of the dyadic sides, with `FCWN1d`).
    RL3 `gramSliceRayleighRates_of_generatorForms`: the two completed-square certificates
        `GeneratorFormAt` of the compression of `W` and of `-W` to the levels with positive
        eigenvalue give `GramSliceRayleighRates`.
    RL4 `clayCompleteCorrelator_of_rayleighRates_farGeometry_twoLoop_and_primitive_or_spectral_`
        `layer3B`: `CFP1` with (UNB) from RL2.

  WHAT THIS IS NOT.  No rate is proved on any lattice: `RayleighRatesAtLastColdHyp` is a
  hypothesis, and it is sufficient for (UNB); it is not shown necessary.  The two other
  hypotheses of `CFP1` stand as hypotheses in RL4.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
import Aperanton.PairLawChainFormAndOneStepSlope4D
import Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.RayleighRatesAtLastColdUnboundedCold4D

noncomputable section

section Weld

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.PairLawChainFormAndOneStepSlope4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D

/-! ## Part 1. RL1: one step of the defect on one side -/

/-- **RL1 (`swapDefect4D_step_of_eventually_rayleigh_stretch`).** `GSTR3d` between the bars
    `1 / 78` and `1 / 75`, on one side. If the box of side `2 N` has defect at most `1 / 80` at
    `β₀`, and at every large truncation, at every coupling `b` of `[β₀, β₁]` where the truncated
    defect at the time `2 N` is at most `1 / 75`, the half-time budget and the two-sided relative
    rates `GramSliceRayleighRates` hold, with `S_max (β₁ - β₀) ≤ 1 / 1950`, then the box of side
    `2 N` has defect at most `1 / 75` at `β₁`. -/
theorem swapDefect4D_step_of_eventually_rayleigh_stretch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {β₀ β₁ γ_dn γ_up S_max : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁)
    (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ 1 / 1950) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hA₀ : swapDefect4D G (charPlaq G R) β₀ (2 * N) ≤ 1 / 80)
    (hsub_ev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Set.Icc β₀ β₁,
      polyAxis0Defect G R b K (2 * N) (slice4 N) ≤ 1 / 75 →
        2 * γ_dn * polyAxis0Defect G R b K N (slice4 N) + γ_up * (1 / 75) ≤ S_max ∧
          GramSliceRayleighRates G (slice4 N) R b K γ_dn γ_up) :
    swapDefect4D G (charPlaq G R) β₁ (2 * N) ≤ 1 / 75 := by
  obtain ⟨hdbl₀, -, -⟩ := kernel_box_facts G R hβ₀.le N
  rw [hdbl₀] at hA₀
  have h0_ev : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R β₀ K (2 * N) (slice4 N) ≤ 1 / 78 :=
    (tendsto_polyAxis0Defect G R hβ₀.le (2 * N) (slice4 N)).eventually
      (Iic_mem_nhds (lt_of_le_of_lt hA₀ (by norm_num)))
  have hexact : exactAxis0Defect G R β₁ (2 * N) (slice4 N) ≤ 1 / 75 :=
    exactAxis0Defect_of_eventually_rayleigh_stretch G (slice4 N) R hβ₀ hβ
      (by norm_num : (1 / 78 : ℝ) ≤ 1 / 75) hγ_dn hγ_up hS
      (le_trans hstep (by norm_num)) N h0_ev hsub_ev
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R (lt_of_lt_of_le hβ₀ hβ).le N
  rwa [hdbl]

/-! ## Part 2. RL2: (UNB) from the rates at the last cold couplings -/

/-- **The hypothesis of RL1 at one side (`RayleighStretchOn`).** At every large truncation, at
    every coupling `b` of `[β₀, β₁]` where the truncated defect at the time `2 N` over the slice
    `slice4 N` is at most `1 / 75`: the half-time budget `2 γ_dn D_K(N) + γ_up / 75 ≤ S_max` and
    the two-sided relative rates of the positive excited levels of the Gram slice. (Asked for
    every instance of `NeZero N`; at `N = 0` it asks nothing.) -/
def RayleighStretchOn (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (N : ℕ) (β₀ β₁ γ_dn γ_up S_max : ℝ) : Prop :=
  ∀ [NeZero N],
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    ∀ᶠ K : ℕ in atTop, ∀ b ∈ Set.Icc β₀ β₁,
      polyAxis0Defect G R b K (2 * N) (slice4 N) ≤ 1 / 75 →
        2 * γ_dn * polyAxis0Defect G R b K N (slice4 N) + γ_up * (1 / 75) ≤ S_max ∧
          GramSliceRayleighRates G (slice4 N) R b K γ_dn γ_up

/-- **The hypothesis of RL2 (`RayleighRatesAtLastColdHyp`).** Below every ceiling `B` there are
    constants `γ_dn, γ_up ≥ 0`, `S_max > 0` and a step `δ > 0` with `S_max δ ≤ 1 / 1950`, the same
    for all sides, such that at infinitely many `k` either the last cold coupling of the side
    `2 ^ k (2 M)` is at least `B`, or `RayleighStretchOn` holds for `N = 2 ^ k M` on the interval
    of length `δ` that starts at that last cold coupling. -/
def RayleighRatesAtLastColdHyp (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) : Prop :=
  ∀ {B : ℝ}, 0 < B →
    ∃ γ_dn γ_up S_max δ : ℝ, 0 ≤ γ_dn ∧ 0 ≤ γ_up ∧ 0 < S_max ∧ 0 < δ ∧ S_max * δ ≤ 1 / 1950 ∧
      ∃ᶠ k : ℕ in atTop,
        B ≤ lastColdOf G L (2 ^ k * (2 * M)) ∨
          RayleighStretchOn G L.carrier.rep (2 ^ k * M)
            (lastColdOf G L (2 ^ k * (2 * M))) (lastColdOf G L (2 ^ k * (2 * M)) + δ)
            γ_dn γ_up S_max

/-- **RL2 (`unboundedCold_of_rayleighRates_at_lastCold`).** The rates at the last cold couplings
    give (UNB): RL1 on `[lastColdOf, lastColdOf + δ]` at the side `2 (2 ^ k M)`, then `FCWN1d`. -/
theorem unboundedCold_of_rayleighRates_at_lastCold (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (hrates : RayleighRatesAtLastColdHyp G L M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  unfold RayleighRatesAtLastColdHyp at hrates
  refine (unboundedCold_iff_frequent_compact_ceiling_step G L (Nat.mul_pos two_pos hM)).mpr
    fun {B} hB ↦ ?_
  obtain ⟨γ_dn, γ_up, S_max, δ, hγd, hγu, hS, hδ, hSδ, hfreq⟩ := hrates hB
  refine ⟨δ, hδ, hfreq.mono fun k hk ↦ ?_⟩
  rcases hk with hk | hk
  · exact Or.inl hk
  · refine Or.inr ?_
    have hN : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
    have hNN : 0 < 2 ^ k * (2 * M) :=
      Nat.mul_pos (pow_pos two_pos k) (Nat.mul_pos two_pos hM)
    have : NeZero (2 ^ k * M) := ⟨hN.ne'⟩
    have : NeZero (2 * (2 ^ k * M)) := ⟨mul_ne_zero two_ne_zero hN.ne'⟩
    have hside : 2 ^ k * (2 * M) = 2 * (2 ^ k * M) := by ring
    have hpos : 0 < lastColdOf G L (2 ^ k * (2 * M)) := lastColdOf_pos G L hNN
    have hcold : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * (2 * M)))
        (2 ^ k * (2 * M)) ≤ 1 / 80 := lastColdOf_mem G L hNN
    unfold RayleighStretchOn at hk
    have hev := hk
    generalize lastColdOf G L (2 ^ k * (2 * M)) = β₀ at hcold hev hpos ⊢
    rw [hside] at hcold ⊢
    have hlen : S_max * (β₀ + δ - β₀) ≤ 1 / 1950 := by
      have e : β₀ + δ - β₀ = δ := by ring
      rw [e]
      exact hSδ
    exact swapDefect4D_step_of_eventually_rayleigh_stretch G L.carrier.rep hpos
      (le_add_of_nonneg_right hδ.le) hγd hγu hS hlen (2 ^ k * M) hcold hev

/-! ## Part 3. RL3: the completed-square certificates give the rates -/

open scoped Classical in
/-- **RL3 (`gramSliceRayleighRates_of_generatorForms`).** The join with section 9DN. For a top
    mode `i₀` of the Gram slice with positive eigenvalue and a matrix `W` whose diagonal is the
    Rayleigh diagonal of the slice's derivative, the two completed-square certificates
    `GeneratorFormAt` of the compression of `W` and of `-W` to the levels with positive
    eigenvalue give `GramSliceRayleighRates`. (On a level with eigenvalue zero the certificate of
    the whole matrix would ask the sign of the top level's rate; the compression does not.) -/
theorem gramSliceRayleighRates_of_generatorForms (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    {γ_dn γ_up : ℝ} (i₀ : SliceMode M d K)
    (htop : gramEig G M R β K i₀ = gramTopEig G M R β K)
    (hpos₀ : 0 < gramEig G M R β K i₀)
    (W : Matrix (SliceMode M d K) (SliceMode M d K) ℝ)
    (hW : ∀ i, W i i = gramRayleighDiag G M R β K i)
    (hdn : GeneratorFormAt
      (W.submatrix (Subtype.val : {i : SliceMode M d K // 0 < gramEig G M R β K i} → _)
        Subtype.val)
      (fun i ↦ gramEig G M R β K i.1) ⟨i₀, hpos₀⟩ γ_dn)
    (hup : GeneratorFormAt
      ((-W).submatrix (Subtype.val : {i : SliceMode M d K // 0 < gramEig G M R β K i} → _)
        Subtype.val)
      (fun i ↦ gramEig G M R β K i.1) ⟨i₀, hpos₀⟩ γ_up) :
    GramSliceRayleighRates G M R β K γ_dn γ_up := by
  refine ⟨i₀, htop, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hmem := hi
    unfold gramExcitedPosModes excitedPosModes at hmem
    have hne : i ≠ i₀ :=
      @Finset.ne_of_mem_erase _ (Classical.decEq _) _ _ _ (Finset.mem_filter.mp hmem).1
    have hposi : 0 < gramEig G M R β K i := (Finset.mem_filter.mp hmem).2
    have h : W i i / gramEig G M R β K i - W i₀ i₀ / gramEig G M R β K i₀ ≤
        γ_dn * Real.log (gramEig G M R β K i₀ / gramEig G M R β K i) :=
      oneSided_of_generatorFormAt _ _ _ hdn ⟨i, hposi⟩
        (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.mem_univ _⟩)
    rw [hW i, hW i₀, htop] at h
    exact h
  · have hmem := hi
    unfold gramExcitedPosModes excitedPosModes at hmem
    have hne : i ≠ i₀ :=
      @Finset.ne_of_mem_erase _ (Classical.decEq _) _ _ _ (Finset.mem_filter.mp hmem).1
    have hposi : 0 < gramEig G M R β K i := (Finset.mem_filter.mp hmem).2
    have h : -W i i / gramEig G M R β K i - -W i₀ i₀ / gramEig G M R β K i₀ ≤
        γ_up * Real.log (gramEig G M R β K i₀ / gramEig G M R β K i) :=
      oneSided_of_generatorFormAt _ _ _ hup ⟨i, hposi⟩
        (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.mem_univ _⟩)
    rw [hW i, hW i₀, htop, neg_div, neg_div] at h
    linarith

end Weld

/-! ## Part 4. RL4: the finish line from the rates -/

section Finish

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

open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D

/-- **RL4.** `CFP1` with (UNB) from RL2: for a simply connected compact simple group with a
    faithful carrier, the rates at the last cold couplings (`RayleighRatesAtLastColdHyp` at some
    base side `M > 0`), the bundle `CoverFarGeometryTwoLoopLayer2AHyp` along the dyadic last-cold
    schedule, and the cluster-free form or the spectral form of the Layer-3B hypothesis at every
    lattice limit give the Clay-complete statement on the correlators. -/
theorem
    clayCompleteCorrelator_of_rayleighRates_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        RayleighRatesAtLastColdHyp G L M →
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
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM hR hfg h3B ↦ ?_⟩
  exact h F_faith hℓ (unboundedCold_of_rayleighRates_at_lastCold G L hM hR) hfg h3B

end Finish

end

end Aperanton.RayleighRatesAtLastColdUnboundedCold4D
