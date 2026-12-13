/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubExpMGFFourLayerMasterWeld4D
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
import Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

/-!
# The spanning-cut-set Layer-2A join, and the grounded finish line from `(UNB)` along the
  dyadic last-cold schedule (`Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D`)

Staked before the first compile in
`DOCS/III-UNB-AND-SPANNING-CUT-SET-LAYER2A-JOIN-GROUNDED-WELD-4D-PREREGISTRATION.md`
(commit `4a66e66ccd`), rows `J0`, `J1`, `J2`, `S1`, `S2`, `U1`, `U2`. The rows `U0`, `U3` and `S3`
were added to that stake in a second commit (`019d2780ec`), made before the output of the first
compile existed.

## What this file proves

- `J0` (`CoverSpanningCutSetLayer2AHyp`, a definition): the Layer-2A bundle
  `CoverSubExpMGFLayer2AHyp` of `SubExpMGFFourLayerMasterWeld4D` with its good event fixed to
  `spanningCutSetGoodEvent4D F_sc ε₀`, without the slots `G_good`, `hG_meas`, `C_lf`, `hlf`.
- `J1` (`coverSubExpMGFLayer2AHyp_of_spanningCutSet`): for every schedule with
  `Tendsto β_sc atTop atTop`, `J0` gives `CoverSubExpMGFLayer2AHyp`. The four slots are filled
  by `SCHF2` (measurability) and `SCHF3b` (the large-field bound) of
  `All20FamiliesSpanningCutSetAndHlfFreeHoffB4D`.
- `J2` (`spanningCutSet_fourLayer_clayComplete4D`): the conclusion of `MGFW3a`
  (`subExpMGF_fourLayer_clayComplete4D`) with its hypothesis `hlayer2A_sc` replaced by `J0`
  under the same quantifiers.
- `S1` (`dyadicLastColdSchedule`, `unboundedCold_iff_tendsto_dyadicLastColdSchedule`): the last
  cold coupling at the side `dyadicConfBase M₀ m = 2 ^ m * M₀` is positive and cold there, and
  `(UNB)` holds iff that schedule tends to infinity.
- `S3` (`unboundedCold_of_cold_along_tendsto_atTop`, `unboundedCold_of_faithfulTwoLoop_cold`,
  added to the staked rows): a cold box at every step of any divergent schedule gives `(UNB)`;
  in particular the hypothesis `hcold_sc` of `MGFW3a` and of `J2` gives `(UNB)` on the cover.
  The cold hypothesis of the Clay-complete statement is the stronger one.
- `S2` (`groundedYangMills4D_of_coldSchedule_minimal_four_walls`): the statement of `MMCG2a`
  (`MasterMinimalCoreContinuumGap4D`) for every positive divergent schedule that is cold at the
  sides `dyadicConfBase M₀ m`, in place of the two-loop schedule.
- `U0` (`groundedYangMills4D_of_coldSchedule_and_spanningCutSet_layer2A`, added to the staked
  rows): for `L` whose carrier is faithful and ANY positive divergent schedule that is cold at
  the sides `dyadicConfBase M₀ m`, `J0` along that schedule gives
  `Nonempty (GroundedYangMills4D G L)`: `SCHF3b` gives the large-field bound, `MGFW1c` turns
  `J0` into the walls of `S2`.
- `U1` (`groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A`): `U0` along the
  schedule of `S1`, which `(UNB)` makes divergent.
- `U2` (`groundedYangMills4D_of_fluxSeq_and_spanningCutSet_layer2A`): `U1` with `(UNB)`
  replaced by the hypothesis `hseq` of `PTFB1b`.
- `U3` (`groundedYangMills4D_of_twoLoop_cold_and_spanningCutSet_layer2A`, added to the staked
  rows): `U0` along the two-loop schedule: the statement of `MMCG2a` with its four walls
  replaced by `J0`.

## What this file does not prove

Every theorem here is conditional. By name:

- `hmgf` (the sub-exponential bound on the spanning-cut-set event), `hmid_tendsto`,
  `hcoarse_af` and the four-point lower bound are conjuncts of `J0`; `J1`, `J2`, `U1` and `U2`
  take `J0` as a hypothesis. In `J2` it is asked for every `M₁`, every divergent `K` and every
  faithful two-loop schedule that is cold at the dyadic sides; in `U1` and `U2` for every
  divergent `K` along the one schedule of `S1`.
- `J2` keeps every other hypothesis of `MGFW3a`: `hcold_sc` (a cold box at every step of the
  faithful two-loop schedule on the cover), `hlayer3A_transfer`, and `hlayer3B`, whose bundle
  `Layer3BSubExpMGFWardOPEHyp` has among its conjuncts an exponential clustering bound at a
  rate `Δ_full`, the limits that state covariance and the Ward identity, spectral witnesses and
  operator-product bounds.
- Changed 2026-11-28 (section 9C of the Clay-synthesis stake page): `hlayer3B` of `J2` is
  `Layer3BSubExpMGFAtLatticeLimitHyp`, the bundle under the premises that the call site in
  `MGFW3a` holds; before this date it was asked of every family `S` with the limit laws, and
  its excited-channel block of every mixed system, a form a degenerate system refutes. No
  hypothesis is proved by this change.
- `S2` takes its four walls (`hoffB`, `hrot`, `hLat_af`, the four-point lower bound) and the
  cold boxes of its schedule as hypotheses.
- `U0` takes the cold boxes of its schedule; `U1` takes `(UNB)`; `U2` takes `hseq`; `U3` takes
  a cold box at every step of the two-loop schedule. `S1` restates `(UNB)`; it does not prove
  it.
- `U0` to `U3` reach `GroundedYangMills4D` only. Nothing here ties the schedule of `S1` to the
  two-loop law, so nothing here reaches `ClayCompleteYangMills4D` from `(UNB)`. `S3` is the
  easy direction only: from `(UNB)` to a cold box at every step of the two-loop schedule there
  is no statement in this file.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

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

noncomputable section

/-! ## Section 1 (`J0`, `J1`, `J2`). The Layer-2A bundle on the spanning-cut-set event -/

/-- **`J0` (`CoverSpanningCutSetLayer2AHyp`).** The Layer-2A hypothesis bundle of the master
    weld with its good event fixed to `spanningCutSetGoodEvent4D F_sc ε₀`: the sub-exponential
    bound `hmgf` on that event, the midpoint approximation, the coarse short-distance law and
    the four-point lower bound. It has no slot for a good event, for its measurability or for a
    large-field bound. -/
def CoverSpanningCutSetLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧ 0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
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

/-- **`J1` (`coverSubExpMGFLayer2AHyp_of_spanningCutSet`).** Along every schedule that tends to
    infinity, `J0` gives the Layer-2A bundle of the master weld: the good event is the
    spanning-cut-set event, measurable by `SCHF2`, and its large-field bound is `SCHF3b` at the
    torus side `twoLoopTorusSide M₁ K m = 2 * (2 ^ K m * dyadicConfBase M₁ m)`. -/
theorem coverSubExpMGFLayer2AHyp_of_spanningCutSet
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hβ_top : Tendsto β_sc atTop atTop)
    (h : CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4, hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4,
    hmgf, hmid, hcoarse, hUrs⟩ := h
  unfold CoverSubExpMGFLayer2AHyp
  refine ⟨C_ann₀, M_mgf, 48 * 81 * (4 / Real.log (100 / 81)) ^ 4, δ_uv, aSeq, s₁,
    fun m R ↦ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R, T₀, δ4,
    hC₀, hM_mgf, ?_, huv_pos, huv_le1, hδ4, ?_, Or.inl hmgf, ?_, hmid, hcoarse, hUrs⟩
  · positivity
  · exact fun m R ↦
      (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
  · filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop F_sc hε₀ hβ_top]
      with m hm R hR1 _
    exact hm (twoLoopTorusSide M₁ K m) (2 ^ K m * dyadicConfBase M₁ m) R rfl hR1

/-- **`J2` (`spanningCutSet_fourLayer_clayComplete4D`).** The conclusion of the four-layer
    master weld `MGFW3a` with its Layer-2A hypothesis replaced by `J0`. Every other hypothesis
    of `MGFW3a` stands as it is there. -/
theorem spanningCutSet_fourLayer_clayComplete4D
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (Δβ_1loop : ℝ)
    (hlayer3A_transfer : ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            let β_G := twoLoopBetaSchedule G L β_cross δβ m
            let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
            let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let Z_sc := killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
            |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
              siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc Z_sc β_sc
                  (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)
    (hlayer3B : Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf Δβ_1loop) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  refine subExpMGF_fourLayer_clayComplete4D L_sc F_sc L π_G hπG_ker_fin hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc ?_ Δβ_1loop hlayer3A_transfer hlayer3B
  intro M₁ _ K hK β_sc₁ δβ_sc₁ hβ₁ hδ₁_lo hδ₁_zero hcold₁
  have hasym := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc hℓ (NeZero.pos M₁) hβ₁
    hδ₁_lo hδ₁_zero strictMono_id
  exact coverSubExpMGFLayer2AHyp_of_spanningCutSet L_sc F_sc hasym.2.2.1
    (hlayer2A_span K hK β_sc₁ δβ_sc₁ hβ₁ hδ₁_lo hδ₁_zero hcold₁)

/-! ## Section 2 (`S1`). The last cold coupling at the dyadic sides -/

/-- **`S1` (`dyadicLastColdSchedule`).** The last cold coupling of `(G, L)` at the side
    `dyadicConfBase M₀ m = 2 ^ m * M₀`. -/
def dyadicLastColdSchedule (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M₀ : ℕ) : ℕ → ℝ :=
  fun m ↦ lastColdOf G L (dyadicConfBase M₀ m)

theorem dyadicLastColdSchedule_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} (hM₀ : 0 < M₀) (m : ℕ) :
    0 < dyadicLastColdSchedule G L M₀ m :=
  lastColdOf_pos G L (dyadicConfBase_pos hM₀ m)

theorem dyadicLastColdSchedule_cold (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} (hM₀ : 0 < M₀) (m : ℕ) :
    swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
      (dyadicConfBase M₀ m) ≤ 1 / 80 :=
  lastColdOf_mem G L (dyadicConfBase_pos hM₀ m)

/-- **`S1` (`unboundedCold_iff_tendsto_dyadicLastColdSchedule`).** `(UNB)` for the carrier of
    `L` holds iff the last cold coupling at the sides `2 ^ m * M₀` tends to infinity. From
    `(UNB)`: a cold box at `(β, N)` gives `β ≤ lastColdOf G L N`, and `lastColdOf_le_far` carries
    it to every side `≥ 32 * N`. -/
theorem unboundedCold_iff_tendsto_dyadicLastColdSchedule (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} (hM₀ : 0 < M₀) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop := by
  constructor
  · intro hU
    refine tendsto_atTop.mpr fun B ↦ ?_
    obtain ⟨β, hBβ, N, hN, hcold⟩ := hU B
    have hβN : β ≤ lastColdOf G L N := le_lastColdOf G L hN hcold
    refine eventually_atTop.mpr ⟨32 * N, fun m hm ↦ ?_⟩
    have hfar : 32 * N ≤ dyadicConfBase M₀ m :=
      calc 32 * N ≤ m := hm
        _ ≤ 2 ^ m := Nat.lt_two_pow_self.le
        _ ≤ 2 ^ m * M₀ := Nat.le_mul_of_pos_right _ hM₀
    exact hBβ.trans (hβN.trans (lastColdOf_le_far G L hN hfar))
  · intro htop B
    obtain ⟨m, hm⟩ := (htop.eventually_ge_atTop B).exists
    exact ⟨dyadicLastColdSchedule G L M₀ m, hm, dyadicConfBase M₀ m, dyadicConfBase_pos hM₀ m,
      dyadicLastColdSchedule_cold G L hM₀ m⟩

/-- **`S3` (`unboundedCold_of_cold_along_tendsto_atTop`, added to the staked rows).** A cold box
    at every step of ANY schedule that tends to infinity gives `(UNB)`: the cold hypotheses of
    `MGFW3a`, `MMCG2a`, `GSC4a`, `J2` and `U3` are each at least as strong as `(UNB)`. The
    converse (from `(UNB)` to a cold box at every step of a schedule with a prescribed law) is
    not proved here or anywhere this file reads. -/
theorem unboundedCold_of_cold_along_tendsto_atTop
    {A : ℝ → ℕ → ℝ} {β_lat : ℕ → ℝ} {N₀ : ℕ → ℕ} (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hβ_top : Tendsto β_lat atTop atTop)
    (hcold : ∀ m : ℕ, A (β_lat m) (N₀ m) ≤ 1 / 80) :
    UnboundedCold A := by
  intro B
  obtain ⟨m, hm⟩ := (hβ_top.eventually_ge_atTop B).exists
  exact ⟨β_lat m, hm, N₀ m, hN₀ m, hcold m⟩

/-- **`S3` on the cover (`unboundedCold_of_faithfulTwoLoop_cold`).** The hypothesis `hcold_sc`
    of the master weld (a cold box at every step of the faithful two-loop schedule) gives
    `(UNB)` for the plaquette function of the faithful carrier. -/
theorem unboundedCold_of_faithfulTwoLoop_cold
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) :
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
  have hasym := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc one_pos (NeZero.pos M₀)
    hβ_sc₀ hδ_sc_lo hδ_sc_zero strictMono_id
  exact unboundedCold_of_cold_along_tendsto_atTop (A := swapDefect4D G_sc F_sc.wilsonPlaq)
    (dyadicConfBase_pos (NeZero.pos M₀)) hasym.2.2.1 hcold_sc

/-! ## Section 3 (`S2`). The grounded finish line on any cold divergent schedule -/

/-- **`S2` (`groundedYangMills4D_of_coldSchedule_minimal_four_walls`).** The statement of
    `MMCG2a` with the two-loop schedule replaced by ANY schedule `β_lat` that is positive, tends
    to infinity and is cold at the sides `dyadicConfBase M₀ m`. The four walls (`hoffB`, `hrot`,
    `hLat_af`, the four-point lower bound) are hypotheses, asked for every divergent `K`. -/
theorem groundedYangMills4D_of_coldSchedule_minimal_four_walls
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_top : Tendsto β_lat atTop atTop)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hUV_walls : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (c_AF : ℝ) (_ : 0 < c_AF)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr L.carrier.wilsonPlaq (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr L.carrier.wilsonPlaq (β_lat m)
                  (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                    (β_lat m)
                    (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              β_lat
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖)) :
    Nonempty (GroundedYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨K, hK⟩ := exists_rescaled_doublings
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
  obtain ⟨hK_top, hdecay⟩ := hK K (fun _ ↦ le_rfl)
  obtain ⟨C₀, hC₀, c_AF, hc_AF, T₀, δ4, hδ4, hoffB, hrot, hLat_af, hUrs4⟩ := hUV_walls K hK_top
  obtain ⟨s₀, _, v₀, _, hv₀, _, hv_floor⟩ := rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF K
    β_lat hLat_af
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hmesh := rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR β_lat hβ_pos
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
    hcold (fun m ↦ (ha_props.2.1 m).le)
    (fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm, ha_props.2.1 m]⟩) hdecay
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf := div_pos (Real.log_pos (by norm_num)) hℓ
  exact (groundedYangMills4D_of_canonicalSchedule (L := L)
    (killingRatio_pos L) (twoLoopTorusSide M₀ K) (twoLoopTorusSide_even M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR β_lat hβ_pos hβ_top
    B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
    hΔ_pos hℓ hmesh T₀ hδ4 hUrs4).2

/-! ## Section 4 (`U0`–`U3`). The grounded finish line from cold boxes and `J0` -/

/-- **`U0` (`groundedYangMills4D_of_coldSchedule_and_spanningCutSet_layer2A`).** For `L` whose
    carrier is faithful and ANY schedule `β_lat` that is positive, tends to infinity and is cold
    at the sides `dyadicConfBase M₀ m`: along it `SCHF3b` gives the large-field bound, `MGFW1c`
    turns `J0` into the walls `hoffB`, `hrot`, `hLat_af`, and `S2` concludes. The cold boxes
    and `J0` are hypotheses. -/
theorem groundedYangMills4D_of_coldSchedule_and_spanningCutSet_layer2A
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_top : Tendsto β_lat atTop atTop)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K β_lat) :
    Nonempty (GroundedYangMills4D G L) := by
  refine groundedYangMills4D_of_coldSchedule_minimal_four_walls G L hℓ β_lat hβ_pos hβ_top
    hcold fun K hK_top ↦ ?_
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4, hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4,
    hmgf, hmid, hcoarse, hUrs⟩ := hlayer2A K hK_top
  have hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
      ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
        (Set.indicator
          (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
            (twoLoopTorusSide M₀ K m) R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
          Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hε₀ hβ_top] with m hm R hR1 _
    exact hm (twoLoopTorusSide M₀ K m) (2 ^ K m * dyadicConfBase M₀ m) R rfl hR1
  obtain ⟨_hCann, hClin_ge1, hcAF_pos, _hann, hoffB_lin, _hiso, hrot, hLat_af, _hvfl, _hperm⟩ :=
    faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ hC₀ hM_mgf huv_pos huv_le1 hK_top
      β_lat aSeq s₁
      (fun m R ↦ spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
        (twoLoopTorusSide M₀ K m) R)
      (fun m R ↦ (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀).2.1)
      hmgf hlf hmid hcoarse
  refine ⟨2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ)), hClin_ge1,
    cAFCube L.repDim (killingRatio L) (simpleLieDim L), hcAF_pos, T₀, δ4, hδ4, ?_, hrot,
    hLat_af, hUrs⟩
  intro k δ hδ
  refine (hoffB_lin k hδ).mono fun m hm y hy_sh hy_bl ↦ ?_
  have hfk : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
    nlinarith
  have h1 : 0 ≤ (2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
    pow_nonneg (le_trans zero_le_one hClin_ge1) k
  have h2 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by positivity
  exact (hm y hy_sh hy_bl).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfk h1) h2)

/-- **`U1` (`groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A`).** `U0` along
    the schedule of `S1`: the last cold coupling at the sides `dyadicConfBase M₀ m`, which
    `(UNB)` makes divergent. `(UNB)` and `J0` along that schedule are hypotheses. -/
theorem groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hU : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq))
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  exact groundedYangMills4D_of_coldSchedule_and_spanningCutSet_layer2A L hfaith hℓ
    (dyadicLastColdSchedule G L M₀) (dyadicLastColdSchedule_pos G L hM₀)
    ((unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU)
    (dyadicLastColdSchedule_cold G L hM₀) hlayer2A

/-- **`U3` (`groundedYangMills4D_of_twoLoop_cold_and_spanningCutSet_layer2A`).** `U0` along the
    two-loop schedule: the statement of `MMCG2a` with its four walls replaced by `J0`. The cold
    box at every step of the two-loop schedule and `J0` are hypotheses. -/
theorem groundedYangMills4D_of_twoLoop_cold_and_spanningCutSet_layer2A
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K (twoLoopBetaSchedule G L β_cross δβ)) :
    Nonempty (GroundedYangMills4D G L) :=
  groundedYangMills4D_of_coldSchedule_and_spanningCutSet_layer2A L hfaith hℓ
    (twoLoopBetaSchedule G L β_cross δβ)
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2 hcold hlayer2A

/-- **`U2` (`groundedYangMills4D_of_fluxSeq_and_spanningCutSet_layer2A`).** `U1` with `(UNB)`
    supplied by `PTFB1b` from its hypothesis `hseq` (a neutral sector cold at `1 / 160` and a
    flux sum that tends to zero, at arbitrarily large couplings), for sign twists `T` on the
    representation of the carrier of `L`. `hseq` and `J0` are hypotheses. -/
theorem groundedYangMills4D_of_fluxSeq_and_spanningCutSet_layer2A
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {A : Type*} [AddCommGroup A] [Fintype A] (T : SignTwists G L.carrier.rep A)
    (hseq : ∀ B : ℝ, ∃ (β : ℝ) (L_seq : ℕ → ℕ)
      (hL_nz : ∀ k : ℕ, NeZero (L_seq k)),
      B ≤ β ∧ 0 ≤ β ∧
      (∀ k : ℕ,
        letI := hL_nz k
        SectorCold (secH G L.carrier.rep β (L_seq k) T.τ)
          (secF G L.carrier.rep β (L_seq k) T.τ) 0 (1 / 160)) ∧
      Tendsto (fun k : ℕ ↦
        letI := hL_nz k
        fluxSum G (charPlaq G L.carrier.rep) β (boxHalf4D (L_seq k)) T.τ) atTop (𝓝 0))
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) :=
  groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A L hfaith hℓ
    (unboundedCold_of_neutralCold_and_fluxSum_tendsto_zero G L.carrier.rep T hseq) hlayer2A

end

end Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
