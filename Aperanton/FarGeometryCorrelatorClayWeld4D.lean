import Aperanton.UnboundedColdCorrelatorClayWeld4D
import Aperanton.FarGeometryOneLemmaHmgfHoffB4D

/-!
# The Clay-complete target on the correlators with the far-geometry lemma in the place of
  `hmgf` (`Aperanton.FarGeometryCorrelatorClayWeld4D`)

Staked before any library text of this file in section 13.16 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`FGC0` to `FGC3`. It joins the module of proposal P4 to the route of P2 and P3. 2026-12-03.

## What this file proves

- `FGC0` (`CoverFarGeometryLayer2AHyp`, a definition): the Layer-2A bundle `J0`
  (`CoverSpanningCutSetLayer2AHyp`) with its conjunct `hmgf` replaced by the far-geometry
  increment bound `FarGeometryIncrementHyp` at a constant `A_G`, and without the data `M_mgf`
  and `ε₀`, which only `hmgf` used. The three other conjuncts (the midpoint approximation, the
  coarse short-distance law, the floor of the fourth cumulant) are cut from the text of `J0`.
- `FGC1` (`coverSpanningCutSetLayer2AHyp_of_farGeometry`): there is `A_G ≥ 1` (the constant of
  `OL2` for `L`) such that, for every faithful carrier with the plaquette function of `L`, every
  divergent number of doublings and every divergent schedule of couplings, `FGC0` at `A_G` gives
  `J0` (with `M_mgf = 12` and `ε₀ = 1`).
- `FGC2` (`clayCompleteCorrelator_of_unboundedCold_farGeometry_and_layer3B_atLatticeLimit`):
  there is `A_G ≥ 1` such that `(UNB)`, `FGC0` at `A_G` along the last cold couplings and the
  Layer-3B hypothesis `UCC0b` along them give `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`.
- `FGC3` (`clayCompleteCorrelator_of_step_exit_farGeometry_and_layer3B_atLatticeLimit`):
  `FGC2` with `(UNB)` replaced by the step `StepS` and the exit `ExitX` at one side.

## The hypotheses its rows take

`FGC3` takes `StepS`, `ExitX`, `FGC0` (the far-geometry increment bound, the midpoint
approximation, the coarse short-distance law and the floor of the fourth cumulant, along the
last cold couplings) and `UCC0b`. The carrier of `L` is asked to be faithful.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.FarGeometryCorrelatorClayWeld4D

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
open Aperanton.UnboundedColdCorrelatorClayWeld4D
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D
open Aperanton.StepAndExitUnboundedCold4D

/-- **`FGC0` (`CoverFarGeometryLayer2AHyp`).** The Layer-2A bundle `J0` with the far-geometry
    increment bound at the constant `A_G` in the place of its conjunct `hmgf`. -/
def CoverFarGeometryLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf A_G : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ δ_uv δ_band : ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann₀ ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < δ_band ∧ 0 < δ4 ∧
    FarGeometryIncrementHyp L_sc F_sc ℓ_conf C_ann₀ δ_uv δ_band A_G M₁ K β_sc ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

/-- **`FGC1` (`coverSpanningCutSetLayer2AHyp_of_farGeometry`).** At the constant `A_G` of
    `OL2`, the bundle `FGC0` gives the Layer-2A bundle `J0`: `OL2` turns the far-geometry
    increment bound into `hmgf` at `M_mgf = 12` and `ε₀ = 1`. -/
theorem coverSpanningCutSetLayer2AHyp_of_farGeometry
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        CoverFarGeometryLayer2AHyp L F ℓ_conf A_G M₁ K β_sc →
        CoverSpanningCutSetLayer2AHyp L F ℓ_conf M₁ K β_sc := by
  obtain ⟨A_G, hAG, h⟩ := hmgf_and_hoffB_of_farGeometry_increment L
  refine ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf} hℓ {M₁} _ {K} hK {β_sc} hβ hfg ↦ ?_⟩
  obtain ⟨C_ann₀, δ_uv, δ_band, aSeq, s₁, T₀, δ4, hC₀, huv_pos, huv_le1, hband, hδ4, hOL,
    hmid, hcoarse, hUrs⟩ := hfg
  have hmgf := (h F hplaq hℓ hC₀ (le_refl (12 : ℝ)) huv_pos huv_le1 one_pos hband hK hβ
    hOL).1
  unfold CoverSpanningCutSetLayer2AHyp
  exact ⟨C_ann₀, 12, δ_uv, 1, aSeq, s₁, T₀, δ4, hC₀, by norm_num, huv_pos, huv_le1, one_pos,
    hδ4, hmgf, hmid, hcoarse, hUrs⟩

/-- **`FGC2`.** There is `A_G ≥ 1` such that `(UNB)`, the bundle `FGC0` at `A_G` along the
    last cold couplings and `UCC0b` along them give the Clay-complete target on the
    correlators: `FGC1` along the schedule that `(UNB)` makes divergent, then `UCC4`. -/
theorem clayCompleteCorrelator_of_unboundedCold_farGeometry_and_layer3B_atLatticeLimit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {E_ope : OPERemainderExponent4D} {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀],
        UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          CoverFarGeometryLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          FreeScheduleLayer3BAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
            (twoLoopSpacing ℓ_conf M₀) (dyadicLastColdSchedule G L M₀)
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
            (Real.log (20 / 17) / ℓ_conf)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, hJ⟩ := coverSpanningCutSetLayer2AHyp_of_farGeometry L
  refine ⟨A_G, hAG, fun {E_ope d_F} F_faith {ℓ_conf} hℓ {M₀} _ hU hfg h3B ↦ ?_⟩
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hβ_top := (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU
  exact clayCompleteCorrelator_of_unboundedCold_spanningCutSet_and_layer3B_atLatticeLimit L
    hfaith F_faith hℓ hU
    (fun K hK ↦ hJ (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ hK hβ_top
      (hfg K hK)) h3B

/-- **`FGC3`.** `FGC2` with `(UNB)` replaced by the step and the exit at one side `M_x` for a
    faithful carrier with the plaquette function of `L` (`SX2`). -/
theorem clayCompleteCorrelator_of_step_exit_farGeometry_and_layer3B_atLatticeLimit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {E_ope : OPERemainderExponent4D} {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
        {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
        ∀ (r₀ : ℕ), 2 ≤ r₀ → ∀ {B_Φ C_rect β_floor β_target c_lo : ℝ},
        0 ≤ B_Φ → 0 ≤ C_rect → 0 ≤ β_floor → 0 < c_lo → β_floor ≤ β_target →
        ∀ (M_x : ℕ) [NeZero M_x],
        StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M_x →
        ExitX G F r₀ B_Φ C_rect β_floor β_target M_x →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          CoverFarGeometryLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          FreeScheduleLayer3BAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
            (twoLoopSpacing ℓ_conf M₀) (dyadicLastColdSchedule G L M₀)
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
            (Real.log (20 / 17) / ℓ_conf)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_and_layer3B_atLatticeLimit L hfaith
  refine ⟨A_G, hAG, fun {E_ope d_F} F_faith {ℓ_conf} hℓ {M₀} _ {d} F hplaq r₀ hr₀
    {B_Φ C_rect β_floor β_target c_lo} hBΦ hC_rect hfloor_nn hc_lo hfl_t M_x _ hS hX hfg
    h3B ↦ ?_⟩
  have hU := (coldBox_and_unboundedCold_of_step_and_exit G F r₀ hr₀ hBΦ hC_rect hfloor_nn
    hc_lo hfl_t M_x hS hX).2
  rw [hplaq] at hU
  exact h F_faith hℓ hU hfg h3B

end

end Aperanton.FarGeometryCorrelatorClayWeld4D
