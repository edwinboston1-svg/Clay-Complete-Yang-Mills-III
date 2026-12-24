/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# Annulus moment bounds in the place of the exponential moment clause of the second premise

Namespace
`Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's mean `ymExpect4D` on the tori `twoLoopTorusSide M₁ K m` along a schedule of couplings,
the centred annulus mean `annulusCondCentred` of the cell field `plaqCubeCellField`, the
statement on the spanning cut set event `CoverSpanningCutSetLayer2AHyp` (root 626) and the
bundle `CoverSubExpMGFLayer2AHyp` of the master weld with their three other clauses (the
midpoint approximation, the coarse short-distance law, the four-point lower bound).

## What it proves

1. `CoverAnnulusOrdersLayer2AHyp`: THE SECOND PREMISE WITH MOMENT BOUNDS. The bundle of the
   master weld with its good events, their measurability, its exponential moment clause and
   its large-field clause replaced by ONE clause: for every `k ≥ 2` there is `C_span` with,
   eventually in `m` and for every radius `R ≥ 1` of the window,
   `E |annulusCondCentred|^k ≤ (c_R C_ann)^k k! R^(-4k) + C_span exp (-(kappaBanachUV R))`.
   The three other clauses are those of the bundle, word for word.
2. `coverAnnulusOrdersLayer2AHyp_of_spanningCutSet`: along every schedule that tends to
   infinity the statement on the spanning cut set event (root 626) gives 1, with
   `C_ann = M_mgf C_ann₀`.
3. `faithful_layer2A_of_annulus_orders_midpointTendsto_and_coarseAF`: the conclusions of
   `faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF` (the master weld's rigid
   branch) from the moment bounds, the midpoint approximation and the coarse short-distance
   law: the off-diagonal bounds with `C_lin = 2 (24^4 C_ann)(1 + δ_uv^(-7))`, the rotation
   limit, the short-distance law of the two-point function and the variance floor.

## The row

The master weld reads its exponential moment clause and its large-field clause in one place:
`hann_uv_of_subexp_mgf_and_largeField_event` (root of `UVShortDistanceAFAndAnnulus4D`) turns
them into the moment bounds of 1, and `faithful_rescaled_hoffB_linear_factorial_of_simple`
takes the moment bounds from there on. Statement 3 is the rigid branch of the master weld
entered at that point. The moment bounds ask, for each `k`, a bound of one mean; a set of
configurations of Wilson's weight at most `C^k k! R^(-4k)` may be put aside at the cost of its
weight times `2^k`, and the set may depend on `k`.

## The constant at the values its hypotheses force

No new constant: `C_ann` stands where the master weld has `M_mgf C_ann₀`, and
`C_lin = 2 (24^4 C_ann)(1 + δ_uv^(-7))` is the constant of root 626's line.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594): the end theorem with 1 in the place of that premise is the set 1223wv, built on 3.

## The controls

Statement 2: the premise of root 1594 gives the premise 1, so the theorem of the set 1223wv
holds what root 1594's first theorem holds. With `C_span = 0` the clause of 1 is the bound
`E |R^4 annulusCondCentred|^k ≤ (c_R C_ann)^k k!`.

## Domain of the theorems

A compact connected simple Lie group with a faithful carrier, the tori and the spacings of the
two-loop line, a schedule of couplings (for 2, one that tends to infinity).
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D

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
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-! ## Section 1. The second premise with moment bounds -/

/-- **THE SECOND PREMISE WITH MOMENT BOUNDS.** The Layer-2A bundle of the master weld with its
    good events, its exponential moment clause and its large-field clause replaced by the
    moment bounds of the centred annulus mean of the cell field: for every `k ≥ 2`,
    `E |annulusCondCentred|^k ≤ (c_R C_ann)^k k! R^(-4k) + C_span exp (-(kappaBanachUV R))`
    eventually in `m` at every radius of the window. The midpoint approximation, the coarse
    short-distance law and the four-point lower bound are those of the bundle. -/
def CoverAnnulusOrdersLayer2AHyp
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann δ_uv : ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < δ4 ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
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

/-- **THE STATEMENT ON THE SPANNING CUT SET EVENT GIVES THE MOMENT BOUNDS.** Along every
    schedule that tends to infinity, the second premise of root 1594 gives the premise with
    moment bounds, at `C_ann = M_mgf C_ann₀`. -/
theorem coverAnnulusOrdersLayer2AHyp_of_spanningCutSet
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hβ_top : Tendsto β_sc atTop atTop)
    (h : CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4, hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4,
    hmgf, hmid, hcoarse, hUrs⟩ := h
  have hs1 : 0 < F_sc.wilsonPlaq 1 := by
    change 0 < charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have habs : ∀ u : G_sc, |F_sc.wilsonPlaq u| ≤ F_sc.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq G_sc F_sc.rep u| ≤ charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G_sc F_sc.rep u
  have hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)ᶜ
          (fun _ ↦ (1 : ℝ))) ≤
        48 * 81 * (4 / Real.log (100 / 81)) ^ 4 *
          Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop F_sc hε₀ hβ_top]
      with m hm R hR1 _
    exact hm (twoLoopTorusSide M₁ K m) (2 ^ K m * dyadicConfBase M₁ m) R rfl hR1
  obtain ⟨hC_ann, hann⟩ :=
    hann_uv_of_subexp_mgf_and_largeField_event G_sc (continuous_charPlaq G_sc F_sc.rep)
      habs hs1 (twoLoopTorusSide M₁ K) F_sc.hc_R_pos hC₀ hM_mgf
      (twoLoopSpacing ℓ_conf M₁) β_sc
      (fun m R ↦ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
      (fun m R ↦ (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1)
      hmgf hlf
  unfold CoverAnnulusOrdersLayer2AHyp
  exact ⟨M_mgf * C_ann₀, δ_uv, aSeq, s₁, T₀, δ4, hC_ann, huv_pos, huv_le1, hδ4, hann, hmid,
    hcoarse, hUrs⟩

/-! ## Section 2. The layer statements from the moment bounds -/

/-- **THE LAYER STATEMENTS FROM THE MOMENT BOUNDS.** The conclusions of the rigid branch of
    the master weld (`faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF`) from the
    moment bounds of the centred annulus mean, the midpoint approximation and the coarse
    short-distance law. -/
theorem faithful_layer2A_of_annulus_orders_midpointTendsto_and_coarseAF
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_ann δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (hmid_tendsto : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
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
              ε_mid m))
    (hcoarse_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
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
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)
    let Z_F := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
    1 ≤ C_ann ∧ 1 ≤ C_lin ∧ 0 < c_AF_sc ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let φ_m := faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1‖)
        atTop (𝓝 0)) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
        atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (Z_F m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
            B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)) ∧
    (∀ (m : ℕ) (g : SignedPerm4) (k : ℕ) (F : SchwartzMap (SpacetimeN k) ℂ),
      latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k (schwartzO4N k (toOrthogonal g) F) =
        latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k F) := by
  intro C_lin c_AF_sc Z_F
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_pos := (twoLoopSpacing_properties hℓ hM₁_pos).1
  obtain ⟨hC_lin_ge1, hoff_lin⟩ :=
    Aperanton.UVCompositeOperatorLocalization4D.faithful_rescaled_hoffB_linear_factorial_of_simple
      F_sc hℓ hC_ann huv_pos huv_le1 hK_top β_sc hann_uv
  have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤ B_shell := by
    intro k _hk δ hδ
    refine ⟨C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))), ?_, hoff_lin k hδ⟩
    have h1 : 0 ≤ C_lin ^ k := pow_nonneg (by linarith [hC_lin_ge1]) k
    have h2 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    positivity
  obtain ⟨ho4_zero, hrot⟩ :=
    midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot F_sc hℓ β_sc K hK_top hoff_shell
      hmid_tendsto
  obtain ⟨hc_AF_pos, hLat_af, s₀, c_uv, v₀, hc_uv, hv₀, _huv_prop, hv_floor⟩ :=
    iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2 L_sc F_sc hℓ K β_sc aSeq s₁ hcoarse_af
  refine ⟨hC_ann, hC_lin_ge1, hc_AF_pos, hann_uv, hoff_lin, ho4_zero, hrot, hLat_af,
    ⟨s₀, c_uv, v₀, hc_uv, hv₀, hv_floor⟩, fun m g k F ↦ ?_⟩
  obtain ⟨hc_conj, hc_inv⟩ := charPlaq_conj_and_inv F_sc.rep
  exact (siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq
    (L := twoLoopTorusSide M₁ K m) hc_conj hc_inv (β_sc m) (ha_pos m)
    (plaqCubeCellField F_sc.wilsonPlaq)
    (fun y U ↦ plaqCubeCellField_cellRefl0 F_sc.wilsonPlaq hc_conj hc_inv y U)
    (fun σ y U ↦ plaqCubeCellField_ofPerm σ F_sc.wilsonPlaq hc_inv y U)).2.2.2 F_sc (Z_F m) g k F

end

end Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
