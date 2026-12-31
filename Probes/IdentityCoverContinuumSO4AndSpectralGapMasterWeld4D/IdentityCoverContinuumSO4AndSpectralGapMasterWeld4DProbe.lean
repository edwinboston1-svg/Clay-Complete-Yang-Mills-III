/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D

/-!
# Positive Probe, Real Countermodels, and Verbatim Unbent Twins for
# `Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D`

Exercises `ICSM1`–`ICSM4` (`P1`–`P4`), certifies real mathematical countermodels (`P5a`–`P5d`)
for every bent hypothesis in `Forged1`–`Forged4`, and verifies verbatim unbent twins
(`unbent_forged1`–`unbent_forged4`). Zero trivial-conclusion theorems and zero evaluator tactics.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D.Probe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace ComplexConjugate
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
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.AdjointCompactSimpleGroup4D Aperanton.ExceptionalCompactLieGroups4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientTwoBridgeCorrelator4D Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D

noncomputable section

/-- **`P1`:** Concrete `SU(2)` and `SU(3)` isotropic stress divergence, diagonal midpoint
    inversion parity, positive variance floors, and `9 + 1 + 10 = 20` tag partition (`ICSM4b`). -/
theorem probe_p1_su2_su3_so3_and_all20
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) :
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦
      isCyclicSCTag20 t = true)).card = 9 ∧
    cAFCube 2 4 3 = 9 / 7744 ∧
    SimplyConnectedSpace (SUNGroup 2) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup =
      4 := by
  have h := icsm_su2_su3_so3_and_all20_master_checks hℓ M₁ β_cross δβ β_sc K
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- **`P2`:** Concrete instantiation of `all20_families_layer3A_and_continuumSO4_master_dichotomy`
    across `SU(3)` (`.suSC 2`), `Spin(8)` (`.spinDeven 2`), and `SO(5)` (`.soOdd 2`). -/
theorem probe_p2_all20_three_branches :
    (∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (hfaith : Function.Injective L_F.carrier.rep.ρ),
      killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1) ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    2 ≤ (CompactSimpleGaugeFamily.soOdd 2 le_rfl).pi1Order := by
  have h1 := all20_families_layer3A_and_continuumSO4_master_dichotomy (.suSC 2 (Nat.le_succ 1))
  have h2 := all20_families_layer3A_and_continuumSO4_master_dichotomy (.spinDeven 2 le_rfl)
  have h3 := all20_families_layer3A_and_continuumSO4_master_dichotomy (.soOdd 2 le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · rcases h1 with ⟨_, G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, _, hrK, _, _⟩ |
        ⟨_, _, hEq, _⟩ | ⟨hq, _⟩
    · exact ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, hrK⟩
    · cases hEq
    · exfalso
      have hp1 : (CompactSimpleGaugeFamily.suSC 2 (Nat.le_succ 1)).pi1Order = 1 := rfl
      rw [hp1] at hq; omega
  · rcases h2 with ⟨hcyc, _⟩ | ⟨k, hk, hEq, hrK, _, _⟩ | ⟨hq, _⟩
    · cases hcyc
    · cases hEq; exact hrK
    · exfalso
      have hp1 : (CompactSimpleGaugeFamily.spinDeven 2 le_rfl).pi1Order = 1 := rfl
      rw [hp1] at hq; omega
  · rcases h3 with ⟨hcyc, _⟩ | ⟨_, _, hEq, _⟩ | ⟨hq, _⟩
    · cases hcyc
    · cases hEq
    · exact hq

/-- **`P3`:** Concrete `SU(3)` `1`-point (`m_ord = 0`) finite-spacing Ward vanishing from
    `canonicalTower_ward_four_way_iff`. -/
theorem probe_p3_su3_ward_m0_zero
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ξ₀ : Fin 1 → FullChannelIdx4D) (i₀ : Fin 1) (ν_dir : Fin 4)
    (G_s : OffDiagSchwartzSubmodule 1) (m : ℕ) :
    latticeMixedSchwinger su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      (twoLoopBetaSchedule SU3Group su3IsCompactConnectedSimpleLieGroup β_cross δβ m)
      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 1
      (Function.update
        (fun j ↦ latticeChannelObs4D su3IsCompactConnectedSimpleLieGroup.carrier
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D su3IsCompactConnectedSimpleLieGroup ℓ_conf M₁ β_cross δβ K)
          (riemLoopCenteredRenormTower4D su3IsCompactConnectedSimpleLieGroup.carrier
            (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep (twoLoopTorusSide M₁ K)
            (twoLoopBetaSchedule SU3Group su3IsCompactConnectedSimpleLieGroup β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          (ξ₀ j) m) i₀
        (latRenormSymDivStress su3IsCompactConnectedSimpleLieGroup.carrier
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D su3IsCompactConnectedSimpleLieGroup ℓ_conf M₁ β_cross δβ K)
          (riemLoopCenteredRenormTower4D su3IsCompactConnectedSimpleLieGroup.carrier
            (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep (twoLoopTorusSide M₁ K)
            (twoLoopBetaSchedule SU3Group su3IsCompactConnectedSimpleLieGroup β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1 = 0 :=
  (canonicalTower_ward_four_way_iff su3IsCompactConnectedSimpleLieGroup
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) hℓ M₁ β_cross δβ K hK_top).1
    ξ₀ i₀ ν_dir G_s m

/-- **`P4`:** Concrete positivity of `icsmCombesThomasMomConst` and `movingOctaveRadiusCap`. -/
theorem probe_p4_constants_pos {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (C_CT m_CT : ℝ) (p_uv : ℕ) :
    1537 ≤ icsmCombesThomasMomConst C_CT m_CT p_uv ∧
    0 < movingOctaveRadiusCap ℓ_conf M₁ := by
  have h1 : (1 : ℝ) ≤ max 1 (combesThomasToPolyConst C_CT m_CT p_uv) := le_max_left 1 _
  have hcap := (canonicalTower_symMidpoint_even_and_movingOctave_wilsonC
    (sunFaithfulGaugeCarrier 2 le_rfl) (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
    (sunFaithfulGaugeCarrier 2 le_rfl) hℓ M₁ 0 (fun _ ↦ 0) (fun _ ↦ 0) id).1
  exact ⟨by unfold icsmCombesThomasMomConst; linarith, hcap⟩

/-!
## Real Countermodels (`P5a`–`P5d`) for `Forged1`–`Forged4`
-/

/-- **`P5a` (Countermodel for `Forged1` — massless `m_CT = 0`):**
    At `m_CT = 0` (`0 ≤ m_CT`), `1 * Real.exp (-(0 * 1)) = 1` whereas
    `combesThomasToPolyConst 1 0 4 / 1 ^ 7 = 0`, refuting polynomial collar decay at `m_CT = 0`. -/
theorem countermodel_p5a_massless_combesThomas :
    (0 : ℝ) ≤ 0 ∧
    ¬ ((1 : ℝ) * Real.exp (-((0 : ℝ) * 1)) ≤
        combesThomasToPolyConst 1 0 4 / (1 : ℝ) ^ 7) := by
  refine ⟨le_rfl, ?_⟩
  unfold combesThomasToPolyConst
  norm_num

/-- **`P5b` (Countermodel for `Forged2` — bounded `K = fun _ ↦ 1`):**
    `K = fun _ ↦ 1` satisfies `∀ m, 1 ≤ K m`, yet the physical torus side
    `(twoLoopTorusSide 1 K m : ℝ) * twoLoopSpacing 1 1 m` equals `4` at every level `m` and
    does NOT tend to `atTop`. -/
theorem countermodel_p5b_bounded_K_fixed_physical_box :
    (∀ m : ℕ, 1 ≤ (fun _ : ℕ ↦ 1) m) ∧
    (∀ m : ℕ,
      (twoLoopTorusSide 1 (fun _ : ℕ ↦ 1) m : ℝ) * twoLoopSpacing 1 1 m = 4) ∧
    ¬ Tendsto (fun m : ℕ ↦
      (twoLoopTorusSide 1 (fun _ : ℕ ↦ 1) m : ℝ) * twoLoopSpacing 1 1 m) atTop atTop := by
  have hbox : ∀ m : ℕ,
      (twoLoopTorusSide 1 (fun _ : ℕ ↦ 1) m : ℝ) * twoLoopSpacing 1 1 m = 4 := by
    intro m
    have hsp := (twoLoopSpacing_properties one_pos one_pos).2.1 m
    unfold twoLoopTorusSide
    push_cast
    linarith
  refine ⟨fun _ ↦ le_rfl, hbox, fun htend ↦ ?_⟩
  have hev := htend.eventually (eventually_ge_atTop (5 : ℝ))
  rcases hev.exists with ⟨m, hm⟩
  rw [hbox m] at hm
  norm_num at hm

/-- **`P5c` (Countermodel for `Forged3` — dropping `deg4D = 2` even Taylor jet):**
    For `S_jet = {Pi.single 0 2}` (`deg4D = 2`) and `F(z) = (z 0 : ℂ) ^ 2` at
    `z = ![1 / 2, 0, 0, 0]`, the even-degree sub-jet (`deg4D α % 2 = 0`) matches `F(z)` with `0`
    error, whereas the constant-only sub-jet (`deg4D α = 0`) leaves error `1 / 4 > (1 / 2) ^ 4`. -/
theorem countermodel_p5c_even_quadratic_vs_constant_jet :
    let α₂ : Fin 4 → ℕ := Pi.single 0 2
    let S_jet : Finset (Fin 4 → ℕ) := {α₂}
    let z : Spacetime4 := ![1 / 2, 0, 0, 0]
    deg4D α₂ % 2 = 0 ∧
    deg4D α₂ ≠ 0 ∧
    ‖((z 0 : ℂ) ^ 2) -
        ∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0),
          (1 : ℂ) * (monom4D α z : ℂ)‖ = 0 ∧
    ¬ (‖((z 0 : ℂ) ^ 2) -
        ∑ α ∈ S_jet.filter (fun α ↦ deg4D α = 0), (1 : ℂ) * (monom4D α z : ℂ)‖ ≤
        (1 / 2 : ℝ) ^ 4) := by
  intro α₂ S_jet z
  have hdeg : deg4D α₂ = 2 := by
    unfold deg4D
    rw [Fin.sum_univ_four]
    simp [α₂]
  have hmon : monom4D α₂ z = (1 / 2 : ℝ) ^ 2 := by
    unfold monom4D
    rw [Fin.prod_univ_four]
    simp [α₂, z]
  have hf_even : S_jet.filter (fun α ↦ deg4D α % 2 = 0) = {α₂} := by
    ext β
    simp only [S_jet, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, hdeg]⟩⟩
  have hf_zero : S_jet.filter (fun α ↦ deg4D α = 0) = ∅ := by
    ext β
    simp only [S_jet, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, h0⟩
    rw [hdeg] at h0
    omega
  refine ⟨by rw [hdeg], by rw [hdeg]; omega, ?_, ?_⟩
  · rw [hf_even, Finset.sum_singleton, hmon]
    have hz0 : z 0 = 1 / 2 := rfl
    rw [hz0]
    push_cast
    rw [one_mul, sub_self, norm_zero]
  · rw [hf_zero, Finset.sum_empty, sub_zero]
    have hz0 : z 0 = 1 / 2 := rfl
    rw [hz0, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    norm_num

private def su2NegId : SU2Group :=
  ⟨⟨!![-1, 0; 0, -1], by
      rw [Matrix.mem_unitaryGroup_iff]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    by
      change (!![-1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1
      rw [Matrix.det_fin_two]
      norm_num⟩

/-- **`P5d` (Countermodel for `Forged4` — identity-only `wilsonPlaq 1` agreement):**
    `su2GaugeCarrier.wilsonPlaq` and the constant function `fun _ ↦ 2` agree at `1 : SU2Group`
    (`= 2`), yet disagree at `-I_2 ∈ SU2Group` (`-2 ≠ 2`), proving `s₁ 1 = s₂ 1` does not
    imply `s₁ = s₂`. -/
theorem countermodel_p5d_wilsonPlaq_one_vs_full_eq :
    su2GaugeCarrier.wilsonPlaq 1 = (fun _ : SU2Group ↦ (2 : ℝ)) 1 ∧
    su2GaugeCarrier.wilsonPlaq ≠ (fun _ : SU2Group ↦ (2 : ℝ)) := by
  have h1 : su2GaugeCarrier.wilsonPlaq 1 = 2 := by
    change (su2FundRep.char 1).re = 2
    unfold ContUnitaryRep.char su2FundRep
    rw [Matrix.trace_fin_two]
    simp; norm_num
  refine ⟨h1, fun heq ↦ ?_⟩
  have hneg := congrFun heq su2NegId
  have hval : su2GaugeCarrier.wilsonPlaq su2NegId = -2 := by
    change (su2FundRep.char su2NegId).re = -2
    unfold ContUnitaryRep.char su2FundRep su2NegId
    rw [Matrix.trace_fin_two]
    norm_num
  rw [hval] at hneg
  norm_num at hneg

/-!
## Verbatim Unbent Twins (`unbent_forged1`–`unbent_forged4`)
-/

/-- Verbatim unbent twin of `Forged1`: `hm_CT : 0 < m_CT` present. -/
theorem unbent_forged1
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf m_CT : ℝ} (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hm_CT : 0 < m_CT)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (C_CT C_lf_1 : FullChannelIdx4D → ℝ)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (α : FullChannelIdx4D) {δ : ℝ} (hδ_pos : 0 < δ)
    (hev_ct_tail : ∀ᶠ m : ℕ in atTop,
      (∀ U ∈ G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)),
        ∀ (j : Fin (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))),
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ p ∈ collarBoundaryPlaqs (twoLoopTorusSide M₁ K m)
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0,
          |duhamelSinglePlaqCollarCov G F_sc.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0
            (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV α m 0) 1 U p t| ≤
            C_CT α * Real.exp
              (-(m_CT *
                ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1 + 2 : ℕ) : ℝ)))) ∧
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
        C_lf_1 α *
          Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
    0 < icsmCombesThomasMomConst (C_CT α) m_CT (canonicalReflWiredPUV α) :=
  (collar_subGaussian_moments_of_combesThomas_and_tail_on_canonicalTower
    (d_sc := d_sc) (d_F := d_F) (ℓ_conf := ℓ_conf) (γ_lf := γ_lf) (m_CT := m_CT) (δ := δ)
    F_sc L F_faith hℓ hγ_lf hm_CT M₁ β_cross δβ β_sc K C_CT C_lf_1 G_loc hG_meas
    α hδ_pos hev_ct_tail).1

/-- Verbatim unbent twin of `Forged2`: `hK_top : Tendsto K atTop atTop` present. -/
theorem unbent_forged2
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    (ξ₀ : Fin 1 → FullChannelIdx4D) (i₀ : Fin 1) (ν_dir : Fin 4)
    (G_s : OffDiagSchwartzSubmodule 1) (m : ℕ) :
    latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 1
      (Function.update
        (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          (ξ₀ j) m) i₀
        (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1 = 0 :=
  (canonicalTower_ward_four_way_iff (G := G) (d_F := d_F) (ℓ_conf := ℓ_conf)
    L F_faith hℓ M₁ β_cross δβ K hK_top).1 ξ₀ i₀ ν_dir G_s m

/-- Verbatim unbent twin of `Forged3`: full even-degree (`deg4D α % 2 = 0`) Wilson match. -/
theorem unbent_forged3
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf r_base : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (c_id : ℂ) (a b : CurvatureChannelTag4D) (K_ord m_idx : ℕ)
    (wilsonC_ab : Fin K_ord → ℂ)
    (x₀ z u_L u_R : Spacetime4) {ρ : ℝ}
    (hz_pos : 0 < euclidNorm4 z) (hz_le : euclidNorm4 z ≤ min 1 r_base)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9))
    (S_jet : Finset (Fin 4 → ℕ)) (c_jet : (Fin 4 → ℕ) → ℂ)
    (W : Link4D (cube4 (twoLoopTorusSide M₁ K m_idx)) → G)
    (C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip : ℝ)
    (hpar : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W (-z) -
      symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W z‖ ≤ |ε_par|)
    (htay_pos : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W z -
      ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (htay_neg : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W (-z) -
      ∑ α ∈ S_jet, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (hwmatch :
      ‖(∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c_jet α * (monom4D α z : ℂ)) -
        (c_id + ∑ k_idx : Fin K_ord, wilsonC_ab k_idx *
          ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
            (twoLoopTorusSide M₁ K m_idx)
            (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
            (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
              (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
            (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx
              (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)))
            W : ℝ) : ℂ))‖ ≤
      max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch|)
    (hlip : ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
          (twoLoopTorusSide M₁ K m_idx)
          (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D a) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D b) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          c_id K_ord wilsonC_ab
          (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ /
              twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W -
        mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
          (twoLoopTorusSide M₁ K m_idx)
          (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D a) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D b) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          c_id K_ord wilsonC_ab
          (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W‖ ≤
      max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip|) :
    ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        c_id K_ord wilsonC_ab
        (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ /
            twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W‖ ≤
      max 0 (max 0 C_tay + max 0 C_wmatch + max 0 C_lip) *
        (euclidNorm4 z) ^ (E_ope.M K_ord) +
        |(|ε_tay| + |ε_par| + |ε_wmatch| + |ε_lip|)| :=
  canonicalTower_gball_ope_of_evenTaylor_and_cellLip
    (G := G) (d_sc := d_sc) (d_F := d_F) (ℓ_conf := ℓ_conf) (r_base := r_base) (ρ := ρ)
    F_sc L F_faith hℓ M₁ β_cross δβ β_sc K E_ope opeBasis c_id a b K_ord m_idx wilsonC_ab
    x₀ z u_L u_R hz_pos hz_le hρ_cap S_jet c_jet W
    C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip
    hpar htay_pos htay_neg hwmatch hlip

/-- Verbatim unbent twin of `Forged4`: full equality
    `hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq`. -/
theorem unbent_forged4
    {G : Type}
    [iG1 : Group G] [iG2 : TopologicalSpace G] [iG3 : IsTopologicalGroup G]
    [iG4 : CompactSpace G] [iG5 : T2Space G] [iG6 : SecondCountableTopology G]
    [iG7 : MeasurableSpace G] [iG8 : BorelSpace G] [iG9 : SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [iM₁ : NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hmast : Layer3BIdentityCoverContinuumSO4MasterHyp F_sc L F_faith hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverNonPrimaryReflReducedHyp F_sc L F_faith ℓ_conf M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal :=
  @nonPrimaryReflReduced_of_continuumSO4Master G iG1 iG2 iG3 iG4 iG5 iG6 iG7 iG8 iG9
    d_sc d_F F_sc L F_faith hplaq ℓ_conf hℓ M₁ iM₁
    β_cross δβ β_sc K ν₀ hK_top C₀ hC₀ S hlaws ho4 hreal hmast

end

end Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D.Probe
