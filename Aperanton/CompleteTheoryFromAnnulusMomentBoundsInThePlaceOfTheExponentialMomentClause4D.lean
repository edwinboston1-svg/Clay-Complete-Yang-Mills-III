/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
import Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D

/-!
# The complete theory from annulus moment bounds in the place of the exponential moment clause

Namespace
`Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The three structures `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
`ClayCompleteFaithfulYangMills4D`; a cold schedule `ColdSchedule`; the second premise with
moment bounds `CoverAnnulusOrdersLayer2AHyp` (the set 1223wu); the tower statement
`FreeBaseTowerClassLayer3BAtScheduleLimitHyp`; the theorem on one torus sequence of
`OnePhysicalTorusSequence4D` and the end theorem of root 1594.

## What it proves

1. `complete_on_one_torus_sequence_of_annulus_orders`: the theorem
   `complete_on_one_torus_sequence` with its Layer-2A premise (the bundle
   `CoverSubExpMGFLayer2AHyp`: good events, an exponential moment on them, a large-field bound
   `C_lf exp (-(kappaBanachUV R))` off them) replaced by `CoverAnnulusOrdersLayer2AHyp`: the
   bounds `E |annulusCondCentred|^k ≤ (c_R C_ann)^k k! R^(-4k) + C_span exp (-(kappaBanachUV R))`
   of the moments of the centred annulus mean of the cell field, `k ≥ 2`. Every other premise
   and the conclusion stand as they are there.
2. `complete_of_cold_schedule_and_annulus_orders`: THE END THEOREM WITH MOMENT BOUNDS. For a
   simply connected compact simple group with a faithful carrier: from one cold schedule, the
   second premise with moment bounds and the tower statement, on the tori of any `K` with
   `m ≤ K m`, the three structures exist.

## The row

Root 1594 takes as its second premise the statement on the spanning cut set event: an
exponential moment of `R^4` times the centred annulus mean on a fixed event. The master weld
reads that premise through the moments of the annulus mean alone (the set 1223wu), and
root 647 holds the off-diagonal bound from the moments of the ball mean of the cell field
(`faithful_hoffB_linear_factorial_of_ballCondExpect_moments`). Here the end theorem takes the
moments of the annulus mean: for each `k`, one mean, with no event, no exponential moment and no
bound of a complement at the rate `exp (-(kappaBanachUV R))`. A proof of the moment clause may
put aside, for each `k`, a set of Wilson's weight at most `C^k k! R^(-4k)`: at radii `R` of the
window `R a_m ≤ δ_uv / 16` a weight `exp (-(p β))` with `p` of the order `k` is of that size,
while the rate `exp (-(kappaBanachUV R))` asks sets with a number of rough cells of the order
`R / β`.

## The constant at the values its hypotheses force

No new constant.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594): after this root the clause to prove is the family of moment bounds of
`CoverAnnulusOrdersLayer2AHyp`.

## The controls

`coverAnnulusOrdersLayer2AHyp_of_spanningCutSet` (the set 1223wu): the second premise of root
1594 gives the premise of 2, so 2 holds the first theorem of root 1594.

## Domain of the theorems

Those of `complete_on_one_torus_sequence` and of root 1594.
-/

set_option autoImplicit false

namespace Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D

noncomputable section

open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D

section OneTorusSequence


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
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D

/-- **ONE TORUS SEQUENCE, WITH MOMENT BOUNDS.** The theorem `complete_on_one_torus_sequence`
    with the moment bounds of the centred annulus mean of the cell field in the place of the
    good events, the exponential moment and the large-field bound of its Layer-2A premise. -/
theorem complete_on_one_torus_sequence_of_annulus_orders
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
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ}
    (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (hcold₁ : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ_G : ℕ → ℝ} (hδG_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m)
    (hδG_zero : Tendsto δβ_G atTop (𝓝 0))
    {Δβ_1loop : ℝ}
    (hβ_match : ∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
    (K : ℕ → ℕ) (hK_level : ∀ m : ℕ, m ≤ K m)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (hlayer2A_at :
      CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3A_at :
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            let β_G := twoLoopBetaSchedule G L β_cross δβ_G m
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
    (hlayer3B_at :
      MixedBoundsForCarrier (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L ℓ_conf
        Δβ_1loop M₁ β_cross δβ_G (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) K
        F_faith) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  let β_sc : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁
  let Z_F : ℕ → ℝ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
  have hK_top : Tendsto K atTop atTop := tendsto_atTop_mono hK_level tendsto_id
  have hdecay_F : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p) atTop (𝓝 0) :=
    diagonal_decay L_sc hℓ F_sc.hc_R_pos K hK_level
  obtain ⟨C_ann, δ_uv, aSeq, s₁, T₀, δ4, hC_ann, huv_pos, huv_le1, hδ4, hann_uv,
    hmid_tendsto, hcoarse_af, hUrs_F⟩ :=
    hlayer2A_at
  have h2A_unified :
      ∃ (C_lin : ℝ), 1 ≤ C_lin ∧
        0 < cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) ∧
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
              C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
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
                twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
                  (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∃ (s₀ : ℕ) (v₀ : ℝ), 0 < v₀ ∧
          let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
          ∀ᶠ m : ℕ in atTop,
            v₀ ≤ (Z_F m) ^ 2 *
              latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
                B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
    obtain ⟨_hCann, hClin_ge1, hcAF_sc_pos, _hann, hoffB_lin, _hiso, hrot_F, hLat_af_F,
      ⟨s₀, _c_uv, v₀, _hc_uv, hv₀, hv_floor_F⟩, _hperm384⟩ :=
      faithful_layer2A_of_annulus_orders_midpointTendsto_and_coarseAF L_sc F_sc hℓ
        hC_ann huv_pos huv_le1 hK_top β_sc aSeq s₁ hann_uv hmid_tendsto hcoarse_af
    refine ⟨2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ)), hClin_ge1,
      hcAF_sc_pos, ?_, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩
    intro k δ hδ
    refine (hoffB_lin k hδ).mono fun m hm y hy_sh hy_bl ↦ ?_
    have hfk : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
      nlinarith
    have h1 : 0 ≤ (2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
      pow_nonneg (le_trans zero_le_one hClin_ge1) k
    have h2 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by positivity
    exact (hm y hy_sh hy_bl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfk h1) h2)
  obtain ⟨C_lin, hClin_ge1, hcAF_sc_pos, hoffB_F, hrot_F, hLat_af_F,
      ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩ :=
    h2A_unified
  have hNg_pos : 0 < simpleLieDim L_sc := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hcAF_sc_pos; unfold cAFCube at hcAF_sc_pos; simp at hcAF_sc_pos
  have hklaws := killingAmplitudeRatio_and_cAFCube_laws F_sc L hNg_pos hcAF_sc_pos
  set ρ : ℝ := killingAmplitudeRatio F_sc L
  have hρ_pos : 0 < ρ := hklaws.1
  have hcAF_G_pos : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc) := hklaws.2.2.1
  have hcAF_eq :
      ρ ^ 2 * cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) =
        cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc) := hklaws.2.2.2.2.2.1
  have hscale := cover_uv_bounds_of_rescaled_Z_sc F_sc
    (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc Z_F K hρ_pos
  let Z_sc : ℕ → ℝ := fun m ↦ ρ * Z_F m
  have hdecay_sc := hscale.2.2.2.1 hdecay_F
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  obtain ⟨hv₀_sc, hv_floor_sc⟩ := hscale.2.2.2.2.1 B.R B.hR B.t₀ B.ht₀ B.f
    B.hf_bdd B.hf_pos hv₀ hv_floor_F
  obtain ⟨hC₀_sc, hoffB_sc⟩ := hscale.2.2.2.2.2.1 hClin_ge1 hoffB_F
  have hrot_sc := hscale.2.2.2.2.2.2.1 hrot_F
  obtain ⟨hδ4_sc, hUrs_sc⟩ := hscale.2.2.2.2.2.2.2 T₀ hδ4 hUrs_F
  obtain ⟨r_UV_3A, hr_uv_3A, hdiff_raw⟩ := hlayer3A_at
  have hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ_G m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
    intro k hk δ hδ
    set δ_eff : ℝ := min δ r_UV_3A
    have hδ_eff_pos : 0 < δ_eff := lt_min hδ hr_uv_3A
    have hδ_eff_le_δ : δ_eff ≤ δ := min_le_left δ r_UV_3A
    have hδ_eff_le_uv : δ_eff ≤ r_UV_3A := min_le_right δ r_UV_3A
    obtain ⟨ε_seq, hε_zero, hev⟩ := hdiff_raw hk hδ_eff_pos hδ_eff_le_uv
    refine ⟨ε_seq, hε_zero, hev.mono fun m hm y hy_sh hy_bl ↦ ?_⟩
    have hy_eff : y ∈ offDiagShell4D k δ_eff := fun i j hij ↦
      le_trans (pow_le_pow_left₀ hδ_eff_pos.le hδ_eff_le_δ 2) (hy_sh i j hij)
    have hm' := hm y hy_eff hy_bl
    dsimp only at hm'
    rw [hβ_match m] at hm'
    exact hm'
  have hβ_sc_pos : ∀ m : ℕ, 0 < β_sc m := fun m ↦
    faithfulTwoLoopBetaSchedule_pos_of_floor F_sc hβ_sc₁ hδ_sc₁_lo m
  obtain ⟨_hΛ_pos, ν₀, hν₀, _hN'_pos, _ha'_pos, _ha'_0, _hIR', _hβ'_pos, _hβ'_top,
    _hgi, _hsh, _hr0, _hloc, _hcont, _h2l, _h1l,
    S, hlaws, hconv_G, _hconv_sc, ho4, hreal, hEuclid, hgap, hSchw1_zero, hUrs, hgrounded⟩ :=
    quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general F_sc L
      hℓ hβc hδG_lo hδG_zero K hK_top β_sc hβ_sc_pos Z_sc hcold₁ hdecay_sc
      B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀_sc hv_floor_sc
      (max 1 ρ * C_lin) hC₀_sc hoffB_sc hrot_sc T₀ hδ4_sc hUrs_sc hsite_diff_ge2
  have hLat_af_sc_ρ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_F (ε / ρ ^ 2) (div_pos hε hρ2_pos)
    refine ⟨r₀, hr₀_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
    refine (hr₀ r hr hr_le hδ h4δ).mono fun m hm x hx0 hx1 ↦ ?_
    have hm_x := hm x hx0 hx1
    have hrad :
        twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
            (euclidNorm4 (x 0 - x 1)) =
          ρ ^ 2 * twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
            (euclidNorm4 (x 0 - x 1)) := by
      rw [← hcAF_eq]
      unfold twoPointRadialAF
      ring
    rw [hscale.1 m 2 x, hrad, ← mul_sub, abs_mul, abs_of_pos hρ2_pos]
    have hmul :
        ρ ^ 2 * (r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))|) ≤ ρ ^ 2 * (ε / ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hm_x hρ2_pos.le
    rw [mul_div_cancel₀ ε hρ2_pos.ne'] at hmul
    linarith
  have hLat_af_ν₀ :=
    quotient_offDiag_hLat_af_general_cover F_sc L hℓ β_cross δβ_G β_sc Z_sc
      (twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc)))
      K hK_top hν₀ hLat_af_sc_ρ (fun {δ_s} hδ_s ↦ hsite_diff_ge2 le_rfl hδ_s)
  have hC₀_ge1 : 1 ≤ max 1 ρ * C_lin + 1 := by linarith
  obtain ⟨base_renorm, z_tr, r_max_sc, γ_lf, M_mgf_mc, r_UV_mc, L_weib, p_uv, c_amp, c_weib,
    B_raw, ψ_sc, δ_Z, L_box, q_ord, C_mon, φ_tamed, θ_sign, Δ_full, δ_mesh, K_mesh,
    S_seq_full, SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hr_sc_zero, hγ_lf, hM_mgf_mc, hr_uv_mc,
    hc_weib, hB_nn, hB_sub,
    hψ_cont, hψ_shift, hψ_bdd, hψ_loc, hweib_joint, hδ_Z,
    hbridge1_loc, hbridge2, hθ_tag, hθ_dichot, hdiff_refl, hrefl_sc_asymp,
    hΔ_full_pos, hΔ_full_le, hδ_mesh, hS_seq_diff, hgapE_full,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G,
    ⟨hR_0mp, ht_0mp, hv_0mp, hf_0mp_bdd, hf_0mp_pos, hrefl_0mp⟩,
    ⟨hR_st, ht_st, hv_st, hf_st_bdd, hf_st_pos, hrefl_st⟩,
    hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩ :=
    hlayer3B_at hC₀_ge1 S hlaws ho4 hreal ν₀
      hβc hδG_lo hδG_zero hK_top hK_level hβ_match hcold₁ hν₀ hconv_G hEuclid hgap
      hSchw1_zero hUrs
      hLat_af_ν₀
  obtain ⟨hcc, hccf⟩ :=
    layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope (iFinKerG := hπG_ker_fin.fintype)
      F_sc π_G L F_faith hℓ hβc hδG_lo
      hδG_zero K hK_top hν₀ hC₀_ge1 S hlaws hconv_G ho4 hEuclid hgap hUrs
      hcAF_G_pos hLat_af_ν₀ base_renorm hz_tr_ne hZ_tr_lim hZ_curv_symm hMix_symm β_sc r_max_sc
      hr_sc_zero
      hγ_lf hM_mgf_mc hr_uv_mc L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub ψ_sc hψ_cont
      hψ_shift hψ_bdd hψ_loc hweib_joint hδ_Z L_box q_ord C_mon φ_tamed
      hbridge1_loc hbridge2 θ_sign hθ_tag hθ_dichot hdiff_refl hrefl_sc_asymp
      hΔ_full_pos hΔ_full_le hδ_mesh K_mesh S_seq_full hS_seq_diff hgapE_full
      SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar
      secPseudo idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress
      secCurv equivCurv hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_lat_eq
      D_so4 hD_one hD_mul hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta
      M_cso4 hM_holo_rot01 hM_scalar hM_pseudo hM_stress hM_curv hM_embedSO4
      hrot_sc_mc hward_G hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos hrefl_0mp
      hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos hrefl_st q_norm hSpec_witnesses
      r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
      hWilsonC_power_log_bound C_ope hsite_ope_sc
  exact ⟨hgrounded, hcc, hccf⟩

end OneTorusSequence

section EndTheorem

open Filter Topology MeasureTheory
open scoped InnerProductSpace
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.SignedWilsonIntervals4D
open Aperanton.OnePhysicalTorusSequence4D Aperanton.FullEnergySpectrum4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]

/-- **THE END THEOREM WITH MOMENT BOUNDS.** The three structures from one cold schedule, the
    moment bounds of the centred annulus mean of the cell field with the three other clauses
    of the second premise, and the tower statement, on the tori of any `K` with `m ≤ K m`. -/
theorem complete_of_cold_schedule_and_annulus_orders
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) := by
  obtain ⟨hb, hlo, h0, hcold⟩ := hcs
  have hid := twoLoopBetaSchedule_eq_faithful_ofSimpleLieGroup L hfaith b e
  have hslope := (hid 0).2
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ b := by
    rw [← hslope]
    exact hb
  have hδG : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ e m := fun m ↦ by
    rw [← hslope]
    exact hlo m
  exact complete_on_one_torus_sequence_of_annulus_orders L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L (MonoidHom.id G)
    (monoidHom_id_ker_finite G) hℓ hb hlo hcold hβc hδG h0
    (fun m ↦ (hid m).1) K hK
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
    h2A
    (layer3A_transfer_of_same_plaq_and_killing L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl ℓ_conf hβc hδG h0
      K (tendsto_atTop_mono hK tendsto_id) fun m ↦ by
        rw [(hid m).1]
        exact hcold m)
    (mixed_of_one_free_tower L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ b e _ K
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hfb)

end EndTheorem

end

end Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
