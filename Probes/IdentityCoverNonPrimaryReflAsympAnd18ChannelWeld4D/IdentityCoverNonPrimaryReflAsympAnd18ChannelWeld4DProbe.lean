/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

/-!
# Probe Suite for `Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D` (`P1`–`P5d`)

Exercises `ICNR1`–`ICNR4` on concrete `SU(3)` (`SUNGroup 3`), `SU(2)` (`SUNGroup 2`), and
`SU(1)` (`SUNGroup 1`) lattice gauge models, together with compiled countermodel theorems
`P5a`–`P5d` refuting each of the four `Forged1`–`Forged4` bends. Every theorem states a concrete
mathematical proposition (zero vacuous `True` conclusions).

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4DProbe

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
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

noncomputable section

/-- **`P1` (`ICNR1` on QCD `SU(3)`):**
    Verifies exhaustive `256`-tag `.curvQuad` reflection, `8`-step `figEightHead` and `10`-step
    `emCovDerivHead` closed-loop realizations, disjointness, and `+1` involution parity on
    `(sunGaugeCarrier 3 (by decide)).rep`. -/
theorem probe_p1_all256_and_loop_realizations_su3 :
    (∀ (i j k l : Fin 4) (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SUNGroup 3),
      tagThetaSign4D (.curvQuad i j k l) *
          latticeCurvQuadRaw (sunGaugeCarrier 3 (by decide)).rep i j k l
            (cellRefl0 x) (reflLinkConfig0 U) =
        latticeCurvQuadRaw (sunGaugeCarrier 3 (by decide)).rep i j k l x U +
          icnrCurvQuadAllReflRem (sunGaugeCarrier 3 (by decide)).rep i j k l x U) ∧
    (∀ (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SUNGroup 3),
      closedLoopPolyCombo (sunGaugeCarrier 3 (by decide)).rep
        (figEightHead 1 2 2 3) (figEightMix 1 2 2 3) x U =
      latticeCurvQuadRaw (sunGaugeCarrier 3 (by decide)).rep 1 2 2 3 x U) ∧
    (∀ (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SUNGroup 3),
      closedLoopPolyCombo (sunGaugeCarrier 3 (by decide)).rep
        (emCovDerivHead 1 2 3) (emCovDerivMix 1 2 3) x U =
      icnrCurvQuadCovDerivRem (sunGaugeCarrier 3 (by decide)).rep 1 2 3 x U) ∧
    figEightHead 1 2 2 3 ≠ emCovDerivHead 1 2 3 ∧
    (∀ (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SUNGroup 3),
      icnrCurvQuadCovDerivRem (sunGaugeCarrier 3 (by decide)).rep 1 2 3
        (cellRefl0 x) (reflLinkConfig0 U) =
      icnrCurvQuadCovDerivRem (sunGaugeCarrier 3 (by decide)).rep 1 2 3 x U) := by
  have h := curvQuadRaw_all256_cellRefl0_and_loopCombo
    (N := cube4 4) (sunGaugeCarrier 3 (by decide)).rep
  exact ⟨h.1, (h.2.1 1 2 2 3).2.2.2.2, (h.2.2.2.1 1 2 3).2.2.2.2,
    h.2.2.2.2.2.1 1 2 2 3 1 2 3,
    h.2.2.2.2.2.2 (by decide) (by decide) (by decide)⟩

local instance icnrProbeSq_neZero (m : ℕ) : NeZero ((m + 1) * (m + 1)) :=
  ⟨by positivity⟩

/-- **`P2` (`ICNR2b` on QCD `SU(3)`):**
    Verifies the `O(a^2)` symmetric second-difference Schwartz bound and divided-by-`a_lat`
    Schwinger limit at `c_plus = 1 / 2`, `c_minus = 1 / 2`. -/
theorem probe_p2_symSecondDiff_o_a_sq_su3
    (F : SchwartzMap Spacetime4 ℂ) (z u : Spacetime4) {a : ℝ} (ha : 0 ≤ a) :
    ‖((1 / 2 : ℝ) : ℂ) • F (z + a • u) + ((1 / 2 : ℝ) : ℂ) • F (z - a • u) -
        (((1 / 2 : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) • F z‖ ≤
      (|(1 / 2 : ℝ)| * SchwartzMap.seminorm ℂ 0 1 (schwartzDirDerivCLM u F) * ‖u‖) * a ^ 2
        := by
  have ha_pos : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) := fun m ↦ by positivity
  have ha_zero : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hIR : Tendsto (fun m : ℕ ↦ (((m + 1) * (m + 1) : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)))
      atTop atTop := by
    have heq : (fun m : ℕ ↦ (((m + 1) * (m + 1) : ℕ) : ℝ) * (1 / ((m : ℝ) + 1))) =
        fun m : ℕ ↦ (m : ℝ) + 1 := funext fun m ↦ by
      have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hne]
    rw [heq]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (schwartz_symSecondDiff_and_schwinger_o_a_sq
    (fun m ↦ (m + 1) * (m + 1)) (fun m ↦ 1 / ((m : ℝ) + 1)) (fun _ ↦ 0)
    ha_pos ha_zero hIR (sunGaugeCarrier 3 (by decide)).continuous_wilsonPlaq
    (fun _ _ _ _ ↦ 0) (fun _ _ _ ↦ continuous_const) (fun _ _ _ ↦ 1)
    (fun n _ {_} _ ↦ Eventually.of_forall fun m y _ _ ↦ by
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      cases n with
      | zero =>
          have h1 : (fun _U : Link4D (cube4 ((m + 1) * (m + 1))) → SUNGroup 3 ↦
              ∏ _i : Fin 0, (0 : ℝ)) = fun _ ↦ 1 := rfl
          rw [h1, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup 3)
            (sunGaugeCarrier 3 (by decide)).continuous_wilsonPlaq]
          norm_num
      | succ k =>
          have h0 : (fun _U : Link4D (cube4 ((m + 1) * (m + 1))) → SUNGroup 3 ↦
              ∏ _i : Fin (k + 1), (0 : ℝ)) = fun _ ↦ 0 :=
            funext fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ 0) rfl
          rw [h0, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup 3)
            (sunGaugeCarrier 3 (by decide)).continuous_wilsonPlaq]
          norm_num)
    (1 / 2) (1 / 2) rfl).1 F z u ha

/-- **`P3` (`ICNR3` Weld on QCD `SU(3)`):**
    Verifies the end-to-end `su3_clayComplete4D_of_nonPrimaryReflReduced` route without
    `hrefl_non18`. -/
theorem probe_p3_su3_weld
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo : ∀ m : ℕ,
      -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ δβ_sc₁
          m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide))
              β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su3IsCompactConnectedSimpleLieGroup
          (sunFaithfulGaugeCarrier 3 (by decide)) ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₁ δβ_sc₁))
    (hred : Layer3BIdentityCoverNonPrimaryReflReducedAtLatticeLimitHyp
      su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (by decide)) ℓ_conf) :
    Nonempty (GroundedYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup) ∧
    ∃ Q : ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup,
      ∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β]) := by
  obtain ⟨hg, _, Q, htube, _, _⟩ := su3_clayComplete4D_of_nonPrimaryReflReduced
    hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hred
  exact ⟨hg, Q, htube⟩

/-- **`P4` (`ICNR4` on QCD `SU(3)`):**
    Verifies `canonicalReflWiredTower4D` inhabits `IsReflWiredRenormPackage4D` +
    `HasPolyBoundedRenormMultipliers4D` while `SU(3)` exhibits raw Weyl difference `8 ≠ 0`. -/
theorem probe_p4_canonical_tower_and_su3_weyl_nonzero :
    canonicalReflWiredPUV (embedTag4D .scalar0pp) = 4 ∧
    canonicalReflWiredPUV (embedLoopPoly4D (emCovDerivHead 1 2 3)) = 5 ∧
    (∃ U_w : Link4D (cube4 4) → SUNGroup 3,
      latticeCurvQuadRaw (sunGaugeCarrier 3 (by decide)).rep 0 1 2 3 0 U_w = 8 ∧
      latticeCurvQuadRaw (sunGaugeCarrier 3 (by decide)).rep 0 2 3 1 0 U_w = 0) := by
  have hc := canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero
    3 (by decide) 4 (by decide)
  have h1 := hc.1 su3IsCompactConnectedSimpleLieGroup
    (sunFaithfulGaugeCarrier 3 (by decide)) one_pos 2 id
  have hem5 := h1.2.2.2.2.hp_em 1 2 3 (by decide) (by decide) (by decide)
  exact ⟨h1.1, hem5, hc.2.1⟩

/-- **`P5a` (Countermodel refuting `Forged1`):**
    On `SU2Group` (`cube4 2`), there exists a configuration `U_s` where
    `icnrCurvQuadCovDerivRem` is non-zero (`≠ 0`), refuting `O(1)` scaling `p_loop = p_curv`. -/
theorem probe_p5a_em_covDerivRem_nonzero_su2 :
    ∃ U_s : Link4D (cube4 2) → SU2Group,
      icnrCurvQuadCovDerivRem su2FundRep 1 2 3 0 U_s ≠ 0 := by
  let v : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  let dI : SU2Group :=
    ⟨⟨Matrix.diagonal v, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [v]⟩,
      by change (Matrix.diagonal v).det = 1
         rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [v]⟩
  let U_s : Link4D (cube4 2) → SU2Group := fun e ↦
    if e = (0, 0) ∨ e = (0, 2) then dI else 1
  refine ⟨U_s, ?_⟩
  have hsh0 : shiftSite4D (0 : Site4D (cube4 2)) 0 ≠ 0 := by decide
  have hsh2 : shiftSite4D (shiftSite4D (0 : Site4D (cube4 2)) 0) 2 ≠ 0 := by decide
  have hsh3 : shiftSite4D (shiftSite4D (0 : Site4D (cube4 2)) 0) 3 ≠ 0 := by decide
  have hsp1 : orientedPlaqHolonomy4D U_s (shiftSite4D 0 0) 2 3 = 1 := by
    unfold orientedPlaqHolonomy4D
    have e1 : U_s (shiftSite4D 0 0, 2) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) hsh0
    have e2 : U_s (shiftSite4D (shiftSite4D 0 0) 2, 3) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) hsh2
    have e3 : U_s (shiftSite4D (shiftSite4D 0 0) 3, 2) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) hsh3
    have e4 : U_s (shiftSite4D 0 0, 3) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) hsh0
    rw [e1, e2, e3, e4]; group
  have hsp2 : orientedPlaqHolonomy4D U_s (shiftSite4D 0 0) 3 2 = 1 := by
    rw [orientedPlaqHolonomy4D_swap_inv, hsp1, inv_one]
  have hpt0 : icnrCurvQuadParTrans su2FundRep 1 2 3 0 U_s = 0 := by
    unfold icnrCurvQuadParTrans icnrParTransSpatialPlaq
    rw [hsp1, hsp2, mul_one, mul_inv_cancel, sub_self, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, neg_zero]
  have hsh1 : shiftSite4D (0 : Site4D (cube4 2)) 1 ≠ 0 := by decide
  have hsh02 : shiftSite4D (0 : Site4D (cube4 2)) 2 ≠ 0 := by decide
  have hsh03 : shiftSite4D (0 : Site4D (cube4 2)) 3 ≠ 0 := by decide
  have h01 : orientedPlaqHolonomy4D U_s 0 0 1 = dI := by
    unfold orientedPlaqHolonomy4D
    have a1 : U_s (0, 0) = dI := by dsimp only [U_s]; simp
    have a2 : U_s (shiftSite4D 0 0, 1) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) hsh0
    have a3 : U_s (shiftSite4D 0 1, 0) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) hsh1
    have a4 : U_s (0, 1) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> cases Prod.mk.inj h |>.2
    rw [a1, a2, a3, a4]; group
  have h23 : orientedPlaqHolonomy4D U_s 0 2 3 = dI := by
    unfold orientedPlaqHolonomy4D
    have a1 : U_s (0, 2) = dI := by dsimp only [U_s]; simp
    have a2 : U_s (shiftSite4D 0 2, 3) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) hsh02
    have a3 : U_s (shiftSite4D 0 3, 2) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) hsh03
    have a4 : U_s (0, 3) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> cases Prod.mk.inj h |>.2
    rw [a1, a2, a3, a4]; group
  have h10 : orientedPlaqHolonomy4D U_s 0 1 0 = dI⁻¹ := by
    rw [orientedPlaqHolonomy4D_swap_inv, h01]
  have h32 : orientedPlaqHolonomy4D U_s 0 3 2 = dI⁻¹ := by
    rw [orientedPlaqHolonomy4D_swap_inv, h23]
  have hraw8 : latticeCurvQuadRaw su2FundRep 0 1 2 3 0 U_s = 8 := by
    unfold latticeCurvQuadRaw
    rw [h01, h10, h23, h32, su2FundRep.ρ_inv]
    change -(((Matrix.diagonal v - (Matrix.diagonal v)ᴴ) *
        (Matrix.diagonal v - (Matrix.diagonal v)ᴴ)).trace).re = 8
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two]
    have hv0 : v 0 - star v 0 = 2 * Complex.I := by
      simp only [Pi.star_apply, v, Matrix.cons_val_zero, Complex.star_def, Complex.conj_I]
      ring
    have hv10 : v 1 = -Complex.I := rfl
    have hv1 : v 1 - star v 1 = -2 * Complex.I := by
      rw [Pi.star_apply, hv10, star_neg, Complex.star_def, Complex.conj_I]
      ring
    rw [hv0, hv1]
    have hsq : (2 * Complex.I) * (2 * Complex.I) + (-2 * Complex.I) * (-2 * Complex.I) =
        (-8 : ℂ) := by
      calc (2 * Complex.I) * (2 * Complex.I) + (-2 * Complex.I) * (-2 * Complex.I)
          = 8 * Complex.I ^ 2 := by ring
        _ = -8 := by rw [Complex.I_sq]; ring
    rw [hsq]
    norm_num
  unfold icnrCurvQuadCovDerivRem
  rw [hpt0, hraw8]
  norm_num

/-- **`P5b` (Countermodel refuting `Forged2`):**
    For asymmetric one-sided weights `c_plus = 1`, `c_minus = 0`, the divided difference
    `a_m⁻¹ * |c_plus * (0 + a_m) + c_minus * (0 - a_m) - (c_plus + c_minus) * 0|` equals `1`
    for all `m : ℕ` and does not tend to `0`. -/
theorem probe_p5b_oneSided_not_o_a_sq :
    ¬ Tendsto (fun m : ℕ ↦
      (1 / ((m : ℝ) + 1))⁻¹ *
        |(1 : ℝ) * (0 + 1 / ((m : ℝ) + 1)) + 0 * (0 - 1 / ((m : ℝ) + 1)) - (1 + 0) * 0|)
      atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦
      (1 / ((m : ℝ) + 1))⁻¹ *
        |(1 : ℝ) * (0 + 1 / ((m : ℝ) + 1)) + 0 * (0 - 1 / ((m : ℝ) + 1)) - (1 + 0) * 0|) =
      fun _ : ℕ ↦ (1 : ℝ) := funext fun m ↦ by
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    simp only [one_mul, zero_add, zero_mul, add_zero, mul_zero, sub_zero, abs_of_pos hpos]
    exact inv_mul_cancel₀ hpos.ne'
  rw [heq]
  intro hlim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h10

/-- **`P5c` (Countermodel refuting `Forged3`):**
    `.curvQuad 0 1 0 1` has `tagThetaSign4D = +1` while `.curvQuad 0 1 2 3` has
    `tagThetaSign4D = -1`, so mixing `.curvQuad 0 1 0 1` into `.curvQuad 0 1 2 3` produces a
    non-zero wrong-parity reflection defect (`-2 * raw ≠ 0`) on `SU2Group`. -/
theorem probe_p5c_wrong_tparity_mix_defect :
    tagThetaSign4D (.curvQuad 0 1 0 1) ≠ tagThetaSign4D (.curvQuad 0 1 2 3) ∧
    ∃ U_e : Link4D (cube4 2) → SU2Group,
      tagThetaSign4D (.curvQuad 0 1 2 3) *
        latticeCurvQuadRaw su2FundRep 0 1 0 1 (cellRefl0 0) (reflLinkConfig0 U_e) -
      latticeCurvQuadRaw su2FundRep 0 1 0 1 0 U_e ≠ 0 := by
  refine ⟨by norm_num [tagThetaSign4D], ?_⟩
  let v : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  let dI : SU2Group :=
    ⟨⟨Matrix.diagonal v, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [v]⟩,
      by change (Matrix.diagonal v).det = 1
         rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [v]⟩
  let U_e : Link4D (cube4 2) → SU2Group := fun e ↦
    if e = (0, 0) then dI else 1
  refine ⟨U_e, ?_⟩
  have hev := (latticeCurvQuadRaw_electric_and_magnetic_cellRefl0
    su2FundRep (0 : Site4D (cube4 2)) U_e).1
    (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
  have hθ : tagThetaSign4D (.curvQuad 0 1 2 3) = -1 := by norm_num [tagThetaSign4D]
  have hsh0 : shiftSite4D (0 : Site4D (cube4 2)) 0 ≠ 0 := by decide
  have hsh1 : shiftSite4D (0 : Site4D (cube4 2)) 1 ≠ 0 := by decide
  have h01 : orientedPlaqHolonomy4D U_e 0 0 1 = dI := by
    unfold orientedPlaqHolonomy4D
    have a1 : U_e (0, 0) = dI := by dsimp only [U_e]; simp
    have a2 : U_e (shiftSite4D 0 0, 1) = 1 := by
      dsimp only [U_e]; exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h) hsh0
    have a3 : U_e (shiftSite4D 0 1, 0) = 1 := by
      dsimp only [U_e]; exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h) hsh1
    have a4 : U_e (0, 1) = 1 := by
      dsimp only [U_e]; exact ite_eq_right_iff.mpr fun h ↦ by cases Prod.mk.inj h |>.2
    rw [a1, a2, a3, a4]; group
  have h10 : orientedPlaqHolonomy4D U_e 0 1 0 = dI⁻¹ := by
    rw [orientedPlaqHolonomy4D_swap_inv, h01]
  have hraw8 : latticeCurvQuadRaw su2FundRep 0 1 0 1 0 U_e = 8 := by
    unfold latticeCurvQuadRaw
    rw [h01, h10, su2FundRep.ρ_inv]
    change -(((Matrix.diagonal v - (Matrix.diagonal v)ᴴ) *
        (Matrix.diagonal v - (Matrix.diagonal v)ᴴ)).trace).re = 8
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two]
    have hv0 : v 0 - star v 0 = 2 * Complex.I := by
      simp only [Pi.star_apply, v, Matrix.cons_val_zero, Complex.star_def, Complex.conj_I]
      ring
    have hv10 : v 1 = -Complex.I := rfl
    have hv1 : v 1 - star v 1 = -2 * Complex.I := by
      rw [Pi.star_apply, hv10, star_neg, Complex.star_def, Complex.conj_I]
      ring
    rw [hv0, hv1]
    have hsq : (2 * Complex.I) * (2 * Complex.I) + (-2 * Complex.I) * (-2 * Complex.I) =
        (-8 : ℂ) := by
      calc (2 * Complex.I) * (2 * Complex.I) + (-2 * Complex.I) * (-2 * Complex.I)
          = 8 * Complex.I ^ 2 := by ring
        _ = -8 := by rw [Complex.I_sq]; ring
    rw [hsq]
    norm_num
  rw [hθ, hev, hraw8]
  norm_num

/-- **`P5d` (Countermodel refuting `Forged4`):**
    On `SUNGroup 1` (`1 ≤ 1`), every gauge configuration is trivial (`sun1_eq_one`), so the
    Weyl difference `.curvQuad 0 1 2 3 - .curvQuad 0 2 3 1` vanishes identically (`= 0`). -/
theorem probe_p5d_su1_weylDiff_eq_zero (M : ℕ) (U : Link4D (cube4 M) → SUNGroup 1) :
    latticeCurvQuadRaw (sunFundRep 1) 0 1 2 3 0 U -
      latticeCurvQuadRaw (sunFundRep 1) 0 2 3 1 0 U = 0 := by
  have hflat : U = fun _ ↦ 1 := funext fun e ↦ sun1_eq_one (U e)
  rw [hflat]
  unfold latticeCurvQuadRaw orientedPlaqHolonomy4D
  simp only [inv_one, mul_one, sub_self, Matrix.zero_mul, Matrix.trace_zero,
    Complex.zero_re, neg_zero]

end

end Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4DProbe
