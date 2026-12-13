/-
  Aperanton/LevelsHalvingUnboundedCold4D.lean -- (B) IS NOT NEEDED: (UNB) AND THE FINISH LINE
  FROM "EVERY LEVEL KEEPS AT LEAST HALF ITS GAP OVER ONE STEP OF THE COUPLING", WITH NO ENTROPY
  BOUND AND NO BUDGET; THE SCALAR LEMMA THAT INTEGRATES A ONE-SIDED RATE TO THAT STATEMENT
  (LH0 TO LH3).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DQ (staked before this module, commit 668e8f2786).  2026-12-05.

  What was on file.  `AdditiveSlackTraceRungAndChiSqMutual4D`, `TRHC2d`
  (`unboundedCold_of_additive_trace_slack_walk`): (UNB) from the comparison
  `normTrace … (βs (j+1)) K (2N) ≤ normTrace … (βs j) K N + 1/800` along any schedule that starts
  at `0` and diverges.  No entropy sum and no half-time budget occur in it.  This module states
  the comparison in the language of the levels and adds the scalar integration lemma.

    LH0 `sq_le_of_oneSided_rate`: a ratio `q ∈ (0, 1]` whose logarithmic derivative is at most
        `γ log(1/q)` on an interval of length at most `(log 2)/γ` has `q(β₁)² ≤ q(β₀)`.
    LH1 `LevelsHalve`, `levelsHalve_self`, `normTrace_double_le_of_levelsHalve`.
    LH2 `unboundedCold_of_levelsHalve_walk`: LH1 into `TRHC2d`, slack zero.
    LH3 the finish line: `CFP1` with (UNB) from LH2.

  WHAT THIS IS NOT.  LH0 is about one differentiable function; that a level of the Gram slice
  has a differentiable branch is not proved here.  `LevelsHalve` is proved on no interacting
  slice.  The walk is `TRHC2d`'s; nothing here is a new walk.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
import Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D
import Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.LevelsHalvingUnboundedCold4D

noncomputable section

section Weld

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

/-! ## Part 0. LH0: the integration of a one-sided rate along one branch -/

/-- **LH0 (`sq_le_of_oneSided_rate`).** For `q` with `0 < q ≤ 1` on `[β₀, β₁]`, derivative `q'`
    there, and the one-sided rate `q' / q ≤ γ log(1 / q)` on the interval, with
    `γ (β₁ - β₀) ≤ log 2`: `q(β₁)² ≤ q(β₀)`. With `ε = log(1/q)` this is `(e^{γβ} ε)' ≥ 0`:
    the gap keeps at least half of itself. No bound from the other side is asked. -/
theorem sq_le_of_oneSided_rate {q q' : ℝ → ℝ} {β₀ β₁ γ : ℝ} (hβ : β₀ ≤ β₁)
    (hlen : γ * (β₁ - β₀) ≤ Real.log 2)
    (hpos : ∀ b ∈ Set.Icc β₀ β₁, 0 < q b) (hle : ∀ b ∈ Set.Icc β₀ β₁, q b ≤ 1)
    (hd : ∀ b ∈ Set.Icc β₀ β₁, HasDerivAt q (q' b) b)
    (hrate : ∀ b ∈ Set.Icc β₀ β₁, q' b / q b ≤ γ * Real.log (1 / q b)) :
    q β₁ ^ 2 ≤ q β₀ := by
  have hlogeq : (fun b ↦ Real.log (1 / q b)) = fun b ↦ -Real.log (q b) :=
    funext fun x ↦ by rw [one_div, Real.log_inv]
  have hgd : ∀ b ∈ Set.Icc β₀ β₁,
      HasDerivAt (fun b ↦ Real.exp (γ * b) * Real.log (1 / q b))
        (Real.exp (γ * b) * (γ * Real.log (1 / q b) - q' b / q b)) b := by
    intro b hb
    have hq := hpos b hb
    have hlin : HasDerivAt (fun x : ℝ ↦ γ * x) γ b := by
      simpa using (hasDerivAt_id b).const_mul γ
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (γ * x)) (Real.exp (γ * b) * γ) b := hlin.exp
    have h2 : HasDerivAt (fun b ↦ Real.log (1 / q b)) (-(q' b / q b)) b := by
      rw [hlogeq]
      exact ((hd b hb).log hq.ne').neg
    have h3 := h1.mul h2
    convert h3 using 1
    ring
  have hmono : MonotoneOn (fun b ↦ Real.exp (γ * b) * Real.log (1 / q b))
      (Set.Icc β₀ β₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc β₀ β₁)
      (fun b hb ↦ (hgd b hb).continuousAt.continuousWithinAt) ?_ ?_
    · intro b hb
      rw [interior_Icc] at hb
      exact (hgd b (Set.Ioo_subset_Icc_self hb)).differentiableAt.differentiableWithinAt
    · intro b hb
      rw [interior_Icc] at hb
      have hb' := Set.Ioo_subset_Icc_self hb
      rw [(hgd b hb').deriv]
      have hr := hrate b hb'
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hl : β₀ ∈ Set.Icc β₀ β₁ := Set.left_mem_Icc.mpr hβ
  have hr : β₁ ∈ Set.Icc β₀ β₁ := Set.right_mem_Icc.mpr hβ
  have h01 : Real.exp (γ * β₀) * Real.log (1 / q β₀) ≤
      Real.exp (γ * β₁) * Real.log (1 / q β₁) := hmono hl hr hβ
  have hq0 := hpos β₀ hl
  have hq1 := hpos β₁ hr
  have hε₀ : 0 ≤ Real.log (1 / q β₀) :=
    Real.log_nonneg ((one_le_div hq0).mpr (hle β₀ hl))
  have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(γ * (β₁ - β₀))) := by
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [← h2]
    exact Real.exp_le_exp.mpr (by linarith)
  have hratio : Real.exp (-(γ * (β₁ - β₀))) = Real.exp (γ * β₀) / Real.exp (γ * β₁) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hpos1 := Real.exp_pos (γ * β₁)
  have h3 : Real.exp (-(γ * (β₁ - β₀))) * Real.log (1 / q β₀) ≤ Real.log (1 / q β₁) := by
    rw [hratio, div_mul_eq_mul_div, div_le_iff₀ hpos1]
    linarith
  have hkey : Real.log (1 / q β₀) / 2 ≤ Real.log (1 / q β₁) := by
    have h4 := mul_le_mul_of_nonneg_right hexp hε₀
    linarith
  rw [one_div, one_div, Real.log_inv, Real.log_inv] at hkey
  have hlog : Real.log (q β₁ ^ 2) ≤ Real.log (q β₀) := by
    rw [Real.log_pow]
    push_cast
    linarith
  exact (Real.log_le_log_iff (pow_pos hq1 2) hq0).mp hlog

/-! ## Part 1. LH1: the statement on the levels of a slice -/

/-- **`LevelsHalve`.** Between the couplings `β₀` and `β₁`, at the truncation `K`: the modes of
    the Gram slice can be matched by a permutation `σ` so that the square of every level ratio
    at `β₁` is at most the matched ratio at `β₀`; in gaps `ε = log(1/ratio)`: every level keeps
    at least half its gap. -/
def LevelsHalve (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β₀ β₁ : ℝ) (K : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (SliceMode M d K),
    ∀ i, gramModeRatio G M R β₁ K (σ i) ^ 2 ≤ gramModeRatio G M R β₀ K i

/-- At one coupling the statement holds (every ratio is in `[0, 1]`). -/
theorem levelsHalve_self (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) : LevelsHalve G M R β β K := by
  refine ⟨Equiv.refl _, fun i ↦ ?_⟩
  have htop : 0 < gramTopEig G M R β K := gramTopEig_pos G R hβ M K
  have h0 : 0 ≤ gramModeRatio G M R β K i := div_nonneg (gramEig_nonneg G M R β K i) htop.le
  have h1 : gramModeRatio G M R β K i ≤ 1 := (div_le_one htop).mpr (gramEig_le_top G M R β K i)
  change gramModeRatio G M R β K i ^ 2 ≤ gramModeRatio G M R β K i
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

/-- **LH1 (`normTrace_double_le_of_levelsHalve`).** `LevelsHalve` gives the comparison of the
    normalised traces across one doubling of the time, at every time `n`. -/
theorem normTrace_double_le_of_levelsHalve (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d) {β₀ β₁ : ℝ}
    (h : LevelsHalve G M R β₀ β₁ K) (n : ℕ) :
    normTrace G M R β₁ K (2 * n) ≤ normTrace G M R β₀ K n := by
  obtain ⟨σ, hσ⟩ := h
  have e : ∀ (b : ℝ) (m : ℕ),
      normTrace G M R b K m = ∑ i, gramModeRatio G M R b K i ^ m := by
    intro b m
    unfold normTrace gramModeRatio
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ (div_pow _ _ _).symm
  rw [e, e]
  calc ∑ i, gramModeRatio G M R β₁ K i ^ (2 * n)
      = ∑ i, gramModeRatio G M R β₁ K (σ i) ^ (2 * n) :=
        (Equiv.sum_comp σ (fun i ↦ gramModeRatio G M R β₁ K i ^ (2 * n))).symm
    _ ≤ ∑ i, gramModeRatio G M R β₀ K i ^ n := Finset.sum_le_sum fun i _ ↦ by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (hσ i) n

/-! ## Part 2. LH2: (UNB) from the levels, with no entropy bound and no budget -/

/-- **LH2 (`unboundedCold_of_levelsHalve_walk`).** For a schedule of couplings that starts at
    `0` and diverges: if at every step, at every side whose box is at most `aW 4`, the levels of
    the slice keep at least half their gap over the step (at every large truncation), then
    (UNB). `TRHC2d` with slack zero. -/
theorem unboundedCold_of_levelsHalve_walk (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    (h0 : βs 0 = 0) (hβs : ∀ j, 0 ≤ βs j) (htop : Tendsto βs atTop atTop)
    (hlev : ∀ (j N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep (βs j) (βs (j + 1)) K) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_additive_trace_slack_walk G C βs h0 hβs htop fun j N _ hA ↦
    (hlev j N hA).mono fun K hK ↦ by
      have h := normTrace_double_le_of_levelsHalve G (slice4 N) C.rep hK N
      linarith

end Weld

/-! ## Part 3. LH3: the finish line from the levels -/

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
open Aperanton.TraceRung

/-- **LH3.** `CFP1` with (UNB) from LH2: for a simply connected compact simple group with a
    faithful carrier, a schedule of couplings that starts at `0` and diverges along which the
    levels of the cold slices keep at least half their gap over each step, the bundle
    `CoverFarGeometryTwoLoopLayer2AHyp` along the dyadic last-cold schedule, and the cluster-free
    form or the spectral form of the Layer-3B hypothesis at every lattice limit give the
    Clay-complete statement on the correlators. -/
theorem
    clayCompleteCorrelator_of_levelsHalve_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] (βs : ℕ → ℝ),
        βs 0 = 0 → (∀ j, 0 ≤ βs j) → Tendsto βs atTop atTop →
        (∀ (j N : ℕ) [NeZero N],
          swapDefect4D G L.carrier.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
          ∀ᶠ K : ℕ in atTop,
            Aperanton.LevelsHalvingUnboundedCold4D.LevelsHalve G (slice4 N) L.carrier.rep
              (βs j) (βs (j + 1)) K) →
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
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ βs h0 hβs htop hlev hfg h3B ↦ ?_⟩
  exact h F_faith hℓ
    (Aperanton.LevelsHalvingUnboundedCold4D.unboundedCold_of_levelsHalve_walk
      G L.carrier βs h0 hβs htop hlev) hfg h3B

end Finish

end

end Aperanton.LevelsHalvingUnboundedCold4D
