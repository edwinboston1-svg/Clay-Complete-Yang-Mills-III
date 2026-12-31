/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

/-!
# Probe Suite for `Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D` (`P1`–`P5d`)

Exercises `IVFS1`–`IVFS4` on concrete `SUNGroup 3` (`SU(3)`) and `SUNGroup 2` (`SU(2)`) lattice
gauge models alongside compiled countermodel theorems `P5a`–`P5d` refuting each of the four
`Forged1`–`Forged4` bends (`0` vacuous `True` conclusions).

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. `CLAY_STATEMENT_4D` remains `OPEN`; the
four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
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
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

noncomputable section

local instance icnrProbeSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- **`P1` (`IVFS1` & `IVFS4` on QCD `SU(3)` and `SU(2)`):**
    Verifies exact zero `fieldMean` (`= 0`), strict `ymExpect4D` mean-square positivity (`> 0`)
    across all `3` floor observables (`0^{-+}`, `2^{++}_{01}`, `ivfsWeylCurvDiff`), `4 × 4`
    `SU(3)` Gram diagonal dominance, and `cAFCube 2 4 3 = 9 / 7744`. -/
theorem probe_p1_su2_su3_floors_and_gram (β : ℝ) :
    cAFCube 2 4 3 = 9 / 7744 ∧
    (∀ j : Fin 3,
      fieldMean (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (cube4 4)
          (ivfsBareFloorObs (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (sunFundRep 3) j) =
        0 ∧
      0 < ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (cube4 4)
          (fun U ↦ (ivfsBareFloorObs (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
            (sunFundRep 3) j 0 U) ^ 2)) ∧
    (∀ i : Fin 4,
      ∑ k ∈ Finset.univ.erase i,
        |ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (cube4 4)
          (fun U ↦ sunPrimaryFourObs 3 (Nat.le_succ 2) 4 β i U *
            sunPrimaryFourObs 3 (Nat.le_succ 2) 4 β k U)| <
        ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (cube4 4)
          (fun U ↦ (sunPrimaryFourObs 3 (Nat.le_succ 2) 4 β i U) ^ 2)) := by
  have h := sun_su2_su3_varianceFloors_fourSectorGram_and_cAFCube
  exact ⟨h.1, h.2.2.1 3 (Nat.le_succ 2) 4 (by decide) β, h.2.2.2.1 4 (by decide) β⟩

/-- **`P2` (`IVFS2a` Sub-Weibull Series Bound at `L = 2`):**
    Verifies the sub-Weibull partial-sum bound at `L = 2` for every `x ≥ 0` and `N : ℕ`. -/
theorem probe_p2_subWeibull_series_bound {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ n ∈ Finset.range N, (x ^ (1 / (2 : ℝ))) ^ n / (Nat.factorial n : ℝ) ≤
      ∑ n ∈ Finset.range N,
        ((1 / 2 : ℝ) ^ n + ((2 : ℝ) ^ (2 - 1) * x) ^ n / (Nat.factorial n : ℝ) ^ 2) :=
  (exp_rpow_inv_nat_le_geom_add_pow_div_factorial_pow (by decide : 1 ≤ 2) hx).2.1 N

/-- **`P3` (`IVFS3a` & `IVFS3g` on QCD `SU(3)`):**
    Verifies exact `O(4)` invariance of `gaussianCurvWickSiteCorr4D` on `cbpbContCurvCovMat` and
    the end-to-end `su3_clayComplete4D_of_so4AndUVFloorReduced` route. -/
theorem probe_p3_su3_so4_wick_and_clay_weld
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo : ∀ m : ℕ,
      -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ β_sc₁ →
        (∀ m : ℕ,
          -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
              β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su3IsCompactConnectedSimpleLieGroup
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) β_sc₁
            δβ_sc₁))
    (hred : Layer3BIdentityCoverSO4AndUVFloorReducedAtLatticeLimitHyp
      su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) hℓ) :
    (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (β : ℝ) {z : Spacetime4},
      0 < euclidNormSq4 z →
      gaussianCurvWickSiteCorr4D 3 (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).c_R 8 β
          (cbpbContCurvCovMat (o4Equiv4 Q z)) =
        gaussianCurvWickSiteCorr4D 3 (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).c_R 8 β
          (cbpbContCurvCovMat z)) ∧
    Nonempty (GroundedYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup) ∧
    ∃ Q : ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup,
      ∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β]) := by
  have hwick := (gaussianCurvWick_cbpb_o4_invariant_and_symanzik_o_a_sq
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) 8).1
  obtain ⟨hg, _, Q, htube, _, _⟩ := su3_clayComplete4D_of_so4AndUVFloorReduced
    hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hred
  exact ⟨hwick, hg, Q, htube⟩

/-- **`P4` (`shortDistanceRefBump4D` Positive-Time Separation Window):**
    Verifies `shortDistanceRefBump4D` has strictly positive squared integral mass and pair
    separation inside `[ℓ_conf / 10, ℓ_conf / 4]`. -/
theorem probe_p4_shortDistanceRefBump_window {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) :
    0 < ((∫ v : Spacetime4, (shortDistanceRefBump4D ℓ_conf hℓ).f v).re) ^ 2 ∧
    ∀ x : SpacetimeN 2,
      (reflPairOffDiag (shortDistanceRefBump4D ℓ_conf hℓ).R
        (shortDistanceRefBump4D ℓ_conf hℓ).hR (shortDistanceRefBump4D ℓ_conf hℓ).t₀
        (shortDistanceRefBump4D ℓ_conf hℓ).ht₀ (shortDistanceRefBump4D ℓ_conf hℓ).f
        (shortDistanceRefBump4D ℓ_conf hℓ).hf_bdd
        (shortDistanceRefBump4D ℓ_conf hℓ).hf_pos).1 x ≠ 0 →
      ℓ_conf / 10 ≤ euclidNorm4 (x 0 - x 1) ∧ euclidNorm4 (x 0 - x 1) ≤ ℓ_conf / 4 := by
  have hp := shortDistanceRefBump4D_props hℓ
  exact ⟨hp.2.2.1, hp.2.2.2⟩

/-- **`P5a` (Countermodel refuting `Forged1`):**
    When the small-field contribution is only `c_fl > 0` instead of `2 * c_fl` while the
    complement contribution has magnitude `c_fl` with opposite sign (`-c_fl`), the total
    expectation `c_fl + (-c_fl) = 0` fails `c_fl ≤ total`. -/
theorem probe_p5a_forged1_margin_cancellation {c_fl : ℝ} (hc : 0 < c_fl) :
    ∃ (E_sf E_lf : ℝ), c_fl ≤ E_sf ∧ |E_lf| ≤ c_fl ∧ ¬ (c_fl ≤ E_sf + E_lf) :=
  ⟨c_fl, -c_fl, le_rfl, by rw [abs_neg, abs_of_pos hc], by linarith⟩

/-- **`P5b` (Countermodel refuting `Forged2`):**
    At `L = 1`, replacing `(n!) ^ L = n!` by `(n!) ^ (L + 1) = (n!) ^ 2` produces exponential
    series terms `(1 / 2) ^ n * (n!) ^ 2 / n! = (1 / 2) ^ n * n!`, which satisfy
    `1 ≤ (1 / 2) ^ n * n!` for all `n ≥ 4` (`n = 4`: `24 / 16 = 3 / 2 ≥ 1`) and fail
    summability (`¬ Summable`). -/
theorem probe_p5b_forged2_extra_factorial_diverges :
    ¬ Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 /
      (Nat.factorial n : ℝ)) := by
  intro hsum
  have hlim := hsum.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at hlim
  have hge1 : ∀ n : ℕ, 4 ≤ n →
      (1 : ℝ) ≤ (1 / 2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 / (Nat.factorial n : ℝ) := by
    intro n hn
    have hfn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hsimp : (1 / 2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 / (Nat.factorial n : ℝ) =
        (Nat.factorial n : ℝ) / (2 : ℝ) ^ n := by
      field_simp [hfn_pos.ne']
      rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    rw [hsimp, one_le_div (by positivity)]
    have hnat : 2 ^ n ≤ Nat.factorial n := by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
      clear hn hfn_pos hsimp hlim hsum
      induction k with
      | zero => decide
      | succ m ih =>
          have h2 : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by ring
          have hf : Nat.factorial (m + 1 + 4) = (m + 5) * Nat.factorial (m + 4) :=
            Nat.factorial_succ (m + 4)
          rw [h2, hf]
          exact Nat.mul_le_mul (by omega) ih
    exact_mod_cast hnat
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 / (Nat.factorial n : ℝ) < 1 :=
    hlim.eventually (Iio_mem_nhds one_pos)
  obtain ⟨N, hN4, hN_lt⟩ := (Filter.eventually_ge_atTop 4 |>.and hev_lt).exists
  linarith [hge1 N hN4]

/-- **`P5c` (Countermodel refuting `Forged3`):**
    An `O(1)` (`a ^ 0`) hypercubic anisotropic kernel (`taxicabOffDiagTwoPoint`) fails `SO(4)`
    invariance under the Pythagorean rotation `rot01Orthogonal (3 / 5) (4 / 5)`. -/
theorem probe_p5c_forged3_o1_anisotropy_fails_so4 :
    ∃ F : OffDiagSchwartzSubmodule 2,
      taxicabOffDiagTwoPoint
        (offDiagO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) ≠
      taxicabOffDiagTwoPoint F :=
  taxicabOffDiagTwoPoint_not_o4.2

/-- **`P5d` (Countermodel refuting `Forged4`):**
    At `D = 2`, two identical unit vectors `v = ![(1 : ℂ), (1 : ℂ)]` satisfy `1 ≤ ‖v
      i‖ ^ 2`,
    `‖⟪v i, v j⟫_ℂ‖ ≤ 1`, and the non-strict margin `((2 - 1 : ℕ) : ℝ) * 1 ≤
      1`, yet fail
    `LinearIndependent ℂ v`. -/
theorem probe_p5d_forged4_nonstrict_gram_dependent :
    (∀ i : Fin 2, (1 : ℝ) ≤ ‖(![(1 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) i‖ ^ 2) ∧
    (∀ i j : Fin 2, i ≠ j →
      ‖⟪(![(1 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) i,
        (![(1 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) j⟫_ℂ‖ ≤ 1) ∧
    (((2 - 1 : ℕ) : ℝ) * 1 ≤ 1) ∧
    ¬ LinearIndependent ℂ (![(1 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) := by
  refine ⟨fun i ↦ by fin_cases i <;> simp,
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp,
    by norm_num, ?_⟩
  intro hli
  have hinj := hli.injective
  have heq : (![(1 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) 0 = (![(1 : ℂ), (1 : ℂ)] : Fin 2 →
    ℂ) 1 := rfl
  exact absurd (hinj heq) (by decide)

/-- **`P6a` (Unbent positive twin of `Forged1`):**
    Restoring `2 * c_fl j ≤ ...` makes `forged1_smallField_floor_margin_refused` compile. -/
theorem probe_p6a_unbent_forged1
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (B : TimePositiveSchwartz4D)
    (ε_sf : ℕ → ℝ) (hε_pos : ∀ m : ℕ, 0 < ε_sf m)
    (c_fl : Fin 3 → ℝ) (hc_pos : ∀ j : Fin 3, 0 < c_fl j)
    (hsf_lo : ∀ j : Fin 3, ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      2 * c_fl j ≤
        (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            ((globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
                (ε_sf m) (twoLoopTorusSide M₁ K m)).indicator
              (fun U ↦
                ivfsBareFloorObs su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                  su3IsCompactConnectedSimpleLieGroup.carrier.rep j
                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
                ivfsBareFloorObs su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                  su3IsCompactConnectedSimpleLieGroup.carrier.rep j
                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U))))
    (hlf_tail : ∀ j : Fin 3, ∀ᶠ m : ℕ in atTop,
      (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
        (ivfsBareFloorBound j su3IsCompactConnectedSimpleLieGroup.repDim) ^ 2 *
        ymExpect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          ((globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
              (ε_sf m) (twoLoopTorusSide M₁ K m))ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) ≤
        c_fl j) :
    ∀ j : Fin 3, 0 < c_fl j * ((∫ v : Spacetime4, B.f v).re) ^ 2 :=
  (reflPair_floor_of_smallField_plaq_twoPoint_floor
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) su3IsCompactConnectedSimpleLieGroup
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) rfl hℓ M₁ β_cross δβ β_sc K B ε_sf hε_pos
    c_fl hc_pos hsf_lo hlf_tail).2.1

/-- **`P6b` (Unbent positive twin of `Forged2`):**
    Restoring `(Nat.factorial n : ℝ) ^ (L_weib α)` makes
      `forged2_extra_factorial_exponent_refused`
    compile. -/
theorem probe_p6b_unbent_forged2
    {ℓ_conf γ_lf M_mom r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hM_nn : 0 ≤ M_mom)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D)
    (L_weib p_uv : FullChannelIdx4D → ℕ) (hL_pos : ∀ α, 1 ≤ L_weib α)
    (c_mom C_lf_1 : FullChannelIdx4D → ℝ) (hc_pos : ∀ α, 0 < c_mom α)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU3Group))
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hmom : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        (∀ (n : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU3Group),
          ballCondExpect SU3Group
            (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
            ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
              (fun U ↦
                |annulusCondCentred SU3Group
                  (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField su3IsCompactConnectedSimpleLieGroup
                    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf M₁ β_cross δβ K base
                    p_uv α m) 0 U| ^ n)) W ≤
          M_mom *
            (c_mom α *
              ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv α)) ^ n *
            (Nat.factorial n : ℝ) ^ (L_weib α)) ∧
        ymExpect4D SU3Group
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) ≤
          C_lf_1 α *
            Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
    1 ≤ 2 + 2 * M_mom :=
  (hintr_mgf_of_collar_subWeibull_integer_moments
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) su3IsCompactConnectedSimpleLieGroup
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) hℓ hM_nn M₁ β_cross δβ β_sc K base
    L_weib p_uv hL_pos c_mom C_lf_1 hc_pos G_loc hG_meas hmom).1

/-- **`P6c` (Unbent positive twin of `Forged3`):**
    Restoring `(a_lat m) ^ 2` makes `forged3_o1_symanzik_anisotropy_refused` compile. -/
theorem probe_p6c_unbent_forged3
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {Higher : Type} (higherRank : Higher → ℕ)
    (φ_basis : ∀ m : ℕ,
      (Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → SU3Group) → ℝ)
    (K_tree : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      SpacetimeN n → ℝ)
    (hK_meas : ∀ n us, Measurable (K_tree n us))
    (hK_bdd : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∃ B_t : ℝ, 0 ≤ B_t ∧ ∀ x ∈ offDiagShell4D n δ, |K_tree
        n us x| ≤ B_t)
    (hK_so4 : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN n),
      K_tree n us (o4EquivN n (⟨R.1, R.2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ x) =
        ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
          (∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2) *
            K_tree n (fun i ↦ ⟨(us i).1, js i⟩) x)
    (K_lat_tree : ℕ → ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      SpacetimeN n → ℝ)
    (C_aniso : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      ℝ → ℝ)
    (hC_nn : ∀ n us δ, 0 ≤ C_aniso n us δ)
    (haniso : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D n δ,
          x ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |K_lat_tree m n us x - K_tree n us x| ≤ C_aniso n us δ * (a_lat m) ^ 2)
    (η_loop : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      ℝ → ℕ → ℝ)
    (hη_zero : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → Tendsto (η_loop n us δ) atTop (𝓝 0))
    (hloop : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D n δ,
          x ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
              (β_lat m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_basis m (us i)) x -
            K_lat_tree m n us x| ≤ η_loop n us δ m)
    (n : ℕ)
    (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
    (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_lat m)
          (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_basis m (us i)) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
        ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
          ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            latticeMixedSchwinger (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
              (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_basis m ⟨(us i).1, js i⟩) F.1)
      atTop (𝓝 0) :=
  hrot_sc_mc_of_so4_tree_kernel_symanzik_o_a_sq_and_loop_rem
    N_lat a_lat β_lat ha_pos ha_zero hIR
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq higherRank φ_basis K_tree hK_meas
    hK_bdd hK_so4 K_lat_tree C_aniso hC_nn haniso η_loop hη_zero hloop n us R F

/-- **`P6d` (Unbent positive twin of `Forged4`):**
    Restoring `((D - 1 : ℕ) : ℝ) * ε_w < v_w` makes `forged4_nonstrict_gram_margin_refused`
    compile. -/
theorem probe_p6d_unbent_forged4
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ch : FullChannelIdx4D → SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (hsep : ∀ D : ℕ,
      ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ) (v_w ε_w v_p ε_p : ℝ),
        (∀ i : Fin D,
          v_w ≤ ‖ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
        (∀ i j : Fin D, i ≠ j →
          ‖⟪ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
            ch (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ ≤ ε_w) ∧
        ((D - 1 : ℕ) : ℝ) * ε_w < v_w ∧
        (∀ i : Fin D,
          v_p ≤ ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2) ∧
        (∀ i j : Fin D, i ≠ j →
          ‖⟪ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
            ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ ≤
              ε_p) ∧
        ((D - 1 : ℕ) : ℝ) * ε_p < v_p) :
    ∀ (m : ℕ) (i : Fin 4),
      ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (sunPrimaryFourObs 3 (Nat.le_succ 2) (twoLoopTorusSide M₁ K m) (β_sc m) i) = 0 ∧
      ∑ j ∈ Finset.univ.erase i,
        |ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦
            sunPrimaryFourObs 3 (Nat.le_succ 2) (twoLoopTorusSide M₁ K m) (β_sc m) i U *
              sunPrimaryFourObs 3 (Nat.le_succ 2) (twoLoopTorusSide M₁ K m) (β_sc m) j U)| <
        ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦
            (sunPrimaryFourObs 3 (Nat.le_succ 2) (twoLoopTorusSide M₁ K m) (β_sc m) i U) ^ 2) :=
  (sun_fourSector_gram_and_filtration_weld 3 (Nat.le_succ 2) M₁ K β_sc ch hsep).1

end

end Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4DProbe
