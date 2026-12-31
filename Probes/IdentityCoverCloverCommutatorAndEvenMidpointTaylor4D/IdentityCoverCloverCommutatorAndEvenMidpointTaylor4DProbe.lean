/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

/-!
# `IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DProbe`
# (`1` Positive Probe + `4` Countermodels)

Exercises every exported theorem family (`ICCE1`–`ICCE4`, including unbent copies of all 4 controls)
of `Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D` with zero `: True` theorems and
zero `let`/`letI`/`have`/`haveI` in `Prop` statements, and compiles constructive countermodels
(`P5a`–`P5d`) refuting all four forged controls (`Forged1`–`Forged4`).

## What this file does not prove

- `(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` is not proved; the 4D Yang–Mills mass
  gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open Aperanton.Psychrotes
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

noncomputable section

/-- **P1 (`ICCE1a`–`ICCE1c`):** Exercises `ymExpect4D_linkMulRight_and_origin_cloverDefect_sd` and
    `curvBilinear_frobInner_and_plaqStress_deficit_bound` on `SU3Group`. -/
theorem p1_right_haar_and_clover_polar_probe
    {M : ℕ} [NeZero M] (P : CurvatureRenormTower4D) (a β : ℝ) (μ ν : Fin 4)
    (x : Site4D (cube4 M)) (A B : SU3Group) (U₃ : Link4D (cube4 M) → SU3Group)
    (e_at : Fin 1 → Site4D (cube4 M) → Link4D (cube4 M))
    (g_step : Fin 1 → SU3Group) :
    ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 M)
      (latWardCloverDefect su3GaugeCarrier su3GaugeCarrier.rep (fun _ ↦ M)
        (fun _ ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq) P a β 0 ν
        e_at g_step (fun _ _ _ ↦ (1 : ℝ)) 0) = 0 ∧
    curvBilinear (charPlaq SU3Group su3GaugeCarrier.rep) A B =
      frobInner (su3GaugeCarrier.rep.ρ A - su3GaugeCarrier.rep.ρ A⁻¹)
        (su3GaugeCarrier.rep.ρ B - 1) ∧
    |plaqStressTensorField su3GaugeCarrier.wilsonPlaq μ ν x U₃| ≤
      96 * (1 - plaqCubeCellField su3GaugeCarrier.wilsonPlaq x U₃) := by
  have h1 := ((ymExpect4D_linkMulRight_and_origin_cloverDefect_sd (G := SU3Group)).2
    su3GaugeCarrier su3GaugeCarrier.rep (fun _ ↦ M)
    (fun _ ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
    (fun _ y ↦ continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq y)
    (fun _ y v U ↦ plaqCubeCellField_shift su3GaugeCarrier.wilsonPlaq y v U)
    P a β 0 ν e_at g_step (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ ↦ continuous_const)).1
  have hpol := curvBilinear_frobInner_and_plaqStress_deficit_bound su3GaugeCarrier.rep
  exact ⟨h1, hpol.2.1 A B, hpol.2.2.2 (by decide) μ ν x U₃⟩

/-- **P2 (`ICCE2a`–`ICCE2b`):** Exercises `evenJetSupport024_laws_and_sixthOrder_ope_bound` and
    `gball_cellLip_of_torusL1Dist_physGrad`. -/
theorem p2_even_jet024_and_torusL1Dist_probe
    {M : ℕ} [NeZero M] (c_jet : (Fin 4 → ℕ) → ℂ) (z p q : Spacetime4)
    {a_sp ρ : ℝ} (ha : 0 < a_sp) (hρ : 0 ≤ ρ)
    (hpq : euclidNormSq4 (p - q) ≤ ρ ^ 2) :
    jetSupportLe5.filter (fun α ↦ deg4D α % 2 = 0) = evenJetSupport024 ∧
    (1 / 2 : ℂ) *
        ((∑ α ∈ jetSupportLe5, c_jet α * (monom4D α z : ℂ)) +
          (∑ α ∈ jetSupportLe5, c_jet α * (monom4D α (-z) : ℂ))) =
      ∑ α ∈ evenJetSupport024, c_jet α * (monom4D α z : ℂ) ∧
    (torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊p μ / a_sp⌋))
      (idxSite (cube4 M) (fun μ ↦ ⌊q μ / a_sp⌋)) : ℝ) * a_sp ≤ 4 * ρ + 4 * a_sp := by
  have hj := evenJetSupport024_laws_and_sixthOrder_ope_bound
  have hl1 := (gball_cellLip_of_torusL1Dist_physGrad SU3Group
    su3GaugeCarrier.continuous_wilsonPlaq 1 (M := M) (r_pair := 0) (K_ord := 0)).1
    ha hρ hpq
  exact ⟨hj.2.2.1, hj.2.2.2.1 c_jet z, hl1⟩

/-- **P3 (`ICCE3a`–`ICCE3f`):** Exercises
    `smallField_evenBox_plaqDeficit_and_stress_secondMoment_bound`,
    `uvAnnulusRadius_eventually_ge_rung_and_combesThomas_weibull`,
    `ward_symDiv_of_origin_stencil_moment_bound`, and
    `spanningCutSet_clayComplete4D_of_simplyConnected_cloverAndEvenJet`. -/
theorem p3_secondMoment_ct_and_crown_probe
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_ce : Layer3BIdentityCoverCloverAndEvenJetKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    (∀ᶠ m : ℕ in atTop,
      1 ≤ uvAnnulusRadius 1 (twoLoopSpacing ℓ_conf M₀ m) ∧
      m ≤ uvAnnulusRadius 1 (twoLoopSpacing ℓ_conf M₀ m)) ∧
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  ⟨uvAnnulusRadius_eventually_ge_rung_and_combesThomas_weibull.2.1 M₀ hℓ zero_lt_one,
    spanningCutSet_clayComplete4D_of_simplyConnected_cloverAndEvenJet L F_sc hplaq hcR hℓ
      hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hlayer3B_ce⟩

/-- **P4 (`ICCE4`):** Concrete `SUNGroup 2` and `SU3Group` check (unbent `ICCE3a` + `ICCE1a`). -/
theorem p4_su2_and_su3_concrete_probe
    {M : ℕ} [NeZero M] (P : CurvatureRenormTower4D) (a β : ℝ)
    (e₀ : Link4D (cube4 M)) (g₂ : SUNGroup 2) (U₃ : Link4D (cube4 M) → SU3Group) :
    ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 M)
      (fun U ↦ Real.exp (linkMulRightDeltaAction
        (sunGaugeCarrier 2 (by decide)).wilsonPlaq β e₀ g₂ U) - 1) = 0 ∧
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ∀ {M_ev n : ℕ} [NeZero M_ev], M_ev = 2 * n → ∀ {β_ev : ℝ}, 2 ≤ β_ev →
        ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
          β_ev (cube4 M_ev)
          (fun U ↦ (1 - plaqCubeCellField
            (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 0 U) ^ 2) ≤
          C_mom * (Real.log β_ev) ^ 2 / β_ev ^ 2 ∧
        ∀ μ' ν' : Fin 4,
          ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
            β_ev (cube4 M_ev)
            (fun U ↦ (plaqStressTensorField
              (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq μ' ν' 0 U) ^ 2) ≤
            (96 : ℝ) ^ 2 * C_mom * (Real.log β_ev) ^ 2 / β_ev ^ 2 := by
  have hc := su2_and_su3_clover_evenJet_and_secondMoment_concrete (M := M) P a β 0 0 e₀ g₂ 0 U₃
    (fun _ _ ↦ (0, 0)) (fun _ ↦ 1)
  have hm := smallField_evenBox_plaqDeficit_and_stress_secondMoment_bound
    (sunFaithfulGaugeCarrier 2 (by decide))
  exact ⟨hc.1, hm⟩

/-! ## Verbatim Unbent Copies of `Forged1`–`Forged4` (`§9BY.3`) -/

theorem unbent_forged1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [hN : ∀ k : ℕ, NeZero (N_lat k)]
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_c : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (hφ_sh : ∀ (k : ℕ) (x v : Site4D (cube4 (N_lat k)))
      (U : Link4D (cube4 (N_lat k)) → G), φ_0pp k (x + v) (shiftConfig v U) = φ_0pp k x U)
    (P : CurvatureRenormTower4D) (a β : ℝ) (k : ℕ) (ν : Fin 4)
    (e_at : Fin 1 → Site4D (cube4 (N_lat k)) → Link4D (cube4 (N_lat k)))
    (g_step : Fin 1 → G)
    (K_pre : Fin 1 → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hK_c : ∀ (α : Fin 1) (x : Site4D (cube4 (N_lat k))), Continuous (K_pre α x)) :
    ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
      (latWardCloverDefect C R_aux N_lat φ_0pp P a β k ν e_at g_step K_pre 0) = 0 :=
  ((ymExpect4D_linkMulRight_and_origin_cloverDefect_sd (G := G)).2
    C R_aux N_lat φ_0pp hφ_c hφ_sh P a β k ν e_at g_step K_pre hK_c).1

theorem unbent_forged2
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (M n : ℕ) [hM : NeZero M] (hMn : M = 2 * n)
    (β : ℝ) (hβ_two : 2 ≤ β) :
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
        (fun U ↦ (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2) ≤
        C_mom * (Real.log β) ^ 2 / β ^ 2 :=
  Exists.elim
    (smallField_evenBox_plaqDeficit_and_stress_secondMoment_bound
      (G_sc := G_sc) (d_sc := d_sc) F_sc)
    fun C_mom h ↦ ⟨C_mom, h.1, (@h.2 M n hM hMn β hβ_two).1⟩

theorem unbent_forged3
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {a_sp ρ : ℝ} (ha : 0 < a_sp) (hρ : 0 ≤ ρ)
    {p q : Spacetime4} (hpq : euclidNormSq4 (p - q) ≤ ρ ^ 2) :
    (torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊p μ / a_sp⌋))
      (idxSite (cube4 M) (fun μ ↦ ⌊q μ / a_sp⌋)) : ℝ) * a_sp ≤
      4 * ρ + 4 * a_sp :=
  (gball_cellLip_of_torusL1Dist_physGrad G (s := s) hs β
    (M := M) (r_pair := 0) (K_ord := 0)).1 (a_sp := a_sp) (ρ := ρ) ha hρ
    (p := p) (q := q) hpq

theorem unbent_forged4
    {ℓ_conf δ : ℝ} (M₁ : ℕ) [hM₁ : NeZero M₁]
    (hℓ : 0 < ℓ_conf) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) ∧
      m ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) :=
  @uvAnnulusRadius_eventually_ge_rung_and_combesThomas_weibull.2.1 ℓ_conf δ M₁ hM₁ hℓ hδ

/-! ## Constructive Countermodels Refuting `Forged1`–`Forged4` -/

private def sampleTraceTower4D : CurvatureRenormTower4D where
  r_mix := fun _ ↦ 0
  Z_0mp := fun _ ↦ 1
  hZ_0mp_pos := fun _ ↦ zero_lt_one
  Z_2pp_diag := fun _ ↦ 1
  hZ_2pp_diag_pos := fun _ ↦ zero_lt_one
  Z_2pp_off := fun _ ↦ 1
  hZ_2pp_off_pos := fun _ ↦ zero_lt_one
  Z_trace_mix := fun _ ↦ 4
  c_trace_sub := fun _ ↦ 0
  Z_curvQuad := fun _ _ _ _ _ ↦ 1
  hZ_curvQuad_pos := fun _ _ _ _ _ ↦ zero_lt_one
  curvQuadMix := fun _ _ _ _ _ _ _ _ _ ↦ 0
  c_curvQuad_trace := fun _ _ _ _ _ ↦ 0
  c_curvQuad_sub := fun _ _ _ _ _ ↦ 0
  Z_poly := fun _ _ ↦ 1
  hZ_poly_pos := fun _ _ ↦ zero_lt_one
  polyMix := fun _ _ ↦ []
  hPolyMix_len := by simp
  hPolyMix_rad := by simp
  c_poly := fun _ _ ↦ 0
  Z_loopPoly := fun _ _ ↦ 1
  hZ_loopPoly_pos := fun _ _ ↦ zero_lt_one
  loopPolyMix := fun _ _ ↦ []
  hLoopPolyMix_rad := by simp
  c_loopPoly := fun _ _ ↦ 0
  Z_auxLoop := fun _ _ ↦ 1
  hZ_auxLoop_pos := fun _ _ ↦ zero_lt_one
  auxLoopMix := fun _ _ ↦ []
  hAuxLoopMix_rad := by simp
  c_auxLoop := fun _ _ ↦ 0

/-- **P5a (Refutes `Forged1` — `Rule 15.6` `ymExpect4D` controls on `SU2Group`):**
    1. Dropping `φ_0pp` shift-invariance in `ICCE1a.2` (`Forged1`) fails on `SU2Group` (`cube4 4`,
       `β = 1`, `a = 1 / 2`): for `φ_bad _ x _ = if x = 0 + e_0 then 2 else 0`,
       `ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 1 (cube4 4) (latWardCloverDefect ... 0) = 2 ≠
       0`;
    2. Likewise, omitting the right-Haar Boltzmann factor in `ICCE1a.1` fails on `SU2Group`
       (`cube4 2`, `β = 1`): `0 < ymExpect4D ... (exp(Δ ∘ linkMulRight) - exp(Δ))`. -/
theorem p5a_forged1_countermodel
    (e_at : Fin 1 → Site4D (cube4 4) → Link4D (cube4 4))
    (g_step : Fin 1 → SU2Group) :
    ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 1 (cube4 4)
      (latWardCloverDefect su2GaugeCarrier su2GaugeCarrier.rep (fun _ ↦ 4)
        (fun _ x _ ↦ if x = 0 + Pi.single 0 1 then (2 : ℝ) else 0)
        sampleTraceTower4D (1 / 2) 1 0 0 e_at g_step (fun _ _ _ ↦ (0 : ℝ)) 0) = 2 ∧
    0 < ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 1 (cube4 2)
      (fun U ↦
        Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne
          (linkMulRight (0, 0) su2NegOne U)) * 1 -
        Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U)) := by
  have hs : Continuous su2GaugeCarrier.wilsonPlaq := su2GaugeCarrier.continuous_wilsonPlaq
  refine ⟨?_, ?_⟩
  · have hne_pm : ((0 : Site4D (cube4 4)) - Pi.single 0 1) ≠ 0 + Pi.single 0 1 := by
      intro h
      have h0 := congrFun h 0
      change (0 : ZMod 4) - 1 = 0 + 1 at h0
      exact absurd h0 (by decide)
    have hpt2 : latWardCloverDefect su2GaugeCarrier su2GaugeCarrier.rep (fun _ ↦ 4)
        (fun _ x _ ↦ if x = 0 + Pi.single 0 1 then (2 : ℝ) else 0)
        sampleTraceTower4D (1 / 2) 1 0 0 e_at g_step (fun _ _ _ ↦ (0 : ℝ)) 0 =
        fun U ↦ 2 * latSymDivStress su2GaugeCarrier.wilsonPlaq 0 0 U + 2 := by
      funext U
      have hdec := latRenormSymDivStress_iso_aniso_trace_decomp su2GaugeCarrier su2GaugeCarrier.rep
        (fun _ ↦ 4) (fun _ x _ ↦ if x = 0 + Pi.single 0 1 then (2 : ℝ) else 0)
        sampleTraceTower4D (1 / 2) 0 0 0 U
      have hsd0 : localFiniteStepSDOp su2GaugeCarrier.wilsonPlaq 1 e_at g_step
          (fun _ _ _ ↦ (0 : ℝ)) 0 U = 0 := by
        unfold localFiniteStepSDOp
        simp
      have hc1 : (1 / 2 : ℝ)⁻¹ * 1 = 2 := by norm_num
      have hc2 : (2 * (1 / 2 : ℝ))⁻¹ * ((1 : ℝ) - 1) = 0 := by norm_num
      have hc3 : (8 * (1 / 2 : ℝ))⁻¹ * 4 = 1 := by norm_num
      unfold latWardCloverDefect
      rw [hdec, hsd0]
      simp only [sampleTraceTower4D, hne_pm, ↓reduceIte]
      rw [hc1, hc2, hc3]
      ring
    have hdiv_c : Continuous (fun U : Link4D (cube4 4) → SU2Group ↦
        latSymDivStress su2GaugeCarrier.wilsonPlaq 0 0 U) := by
      unfold latSymDivStress latSymDiffStress
      exact continuous_finsetSum _ fun ν _ ↦
        continuous_const.mul ((continuous_plaqStressTensorField hs 0 ν _).sub
          (continuous_plaqStressTensorField hs 0 ν _))
    have hdiv0 : ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 1 (cube4 4)
        (fun U ↦ latSymDivStress su2GaugeCarrier.wilsonPlaq 0 0 U) = 0 := by
      have h0 := (ymExpect4D_latDivStress_mul_shiftInv_eq_zero SU2Group hs 1 0
        (0 : Site4D (cube4 4)) (O := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ rfl)).2
      simpa only [mul_one] using h0
    rw [hpt2, WilsonTimeSymmetries4D.ymExpect4D_add SU2Group hs 1 (cube4 4)
      (F := fun U ↦ 2 * latSymDivStress su2GaugeCarrier.wilsonPlaq 0 0 U)
      (F' := fun _ ↦ (2 : ℝ)) (continuous_const.mul hdiv_c) continuous_const,
      WilsonTimeSymmetries4D.ymExpect4D_const_mul SU2Group su2GaugeCarrier.wilsonPlaq 1
      (cube4 4) 2, hdiv0, WilsonTimeSymmetries4D.ymExpect4D_const SU2Group hs 1 (cube4 4) 2]
    norm_num
  · have hcomm : ∀ u : SU2Group, u * su2NegOne = su2NegOne * u := fun u ↦
      (Subgroup.mem_center_iff.mp ((su2_mem_center_iff su2NegOne).mpr (Or.inr rfl))) u
    have hsq : su2NegOne * su2NegOne = 1 :=
      Subtype.ext (Subtype.ext (by
        rw [Aperanton.LatticeGaugeModel4D.su2_coe_mul, su2NegOne_val,
          Aperanton.LatticeGaugeModel4D.su2_coe_one]
        norm_num))
    have hmr_eq : ∀ U : Link4D (cube4 2) → SU2Group,
        linkMulRight (0, 0) su2NegOne U = linkMul (0, 0) su2NegOne U := fun U ↦ by
      funext e
      unfold linkMulRight linkMul
      split_ifs with h
      · exact hcomm (U e)
      · rfl
    have hinv : ∀ U : Link4D (cube4 2) → SU2Group,
        linkMul (0, 0) su2NegOne (linkMul (0, 0) su2NegOne U) = U := fun U ↦ by
      funext e
      unfold linkMul
      by_cases h : e = (0, 0)
      · simp only [h, ↓reduceIte, ← mul_assoc, hsq, one_mul]
      · simp only [h, ↓reduceIte]
    have hdel_neg : ∀ U : Link4D (cube4 2) → SU2Group,
        linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne
            (linkMulRight (0, 0) su2NegOne U) =
          -linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U := fun U ↦ by
      rw [hmr_eq U]
      unfold linkMulDeltaAction
      rw [hinv U]
      simp only [one_mul]
      rw [← Finset.sum_neg_distrib]
      simp only [neg_sub]
    have hd_c := continuous_linkMulDeltaAction_config hs 1 ((0, 0) : Link4D (cube4 2)) su2NegOne
    let A_f : (Link4D (cube4 2) → SU2Group) → ℝ := fun U ↦
      Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne
        (linkMulRight (0, 0) su2NegOne U)) * 1 -
      Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U)
    let B_f : (Link4D (cube4 2) → SU2Group) → ℝ := fun U ↦
      2 * (Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U) - 1)
    have hA_eq : A_f = fun U ↦
        Real.exp (-linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U) -
          Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U) := by
      funext U; dsimp only [A_f]; rw [hdel_neg U, mul_one]
    have hA_c : Continuous A_f := by
      rw [hA_eq]
      exact (Real.continuous_exp.comp hd_c.neg).sub (Real.continuous_exp.comp hd_c)
    have hB_c : Continuous B_f :=
      continuous_const.mul ((Real.continuous_exp.comp hd_c).sub continuous_const)
    have hsd1 := (ymExpect4D_linkMul_schwingerDyson SU2Group (N := cube4 2) hs 1
      (0, 0) su2NegOne (F := fun _ ↦ (1 : ℝ)) continuous_const).2.1
    have hB0 : ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 1 (cube4 2) B_f = 0 := by
      dsimp only [B_f]
      rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul SU2Group su2GaugeCarrier.wilsonPlaq 1
        (cube4 2) 2]
      have heq1 : (fun U : Link4D (cube4 2) → SU2Group ↦
          Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U) - 1) =
          fun U ↦ (1 : ℝ) *
            (Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U) - 1) +
            ((1 : ℝ) - 1) := by funext _; ring
      rw [heq1, hsd1, mul_zero]
    have hAB_eq : (fun U ↦ A_f U + B_f U) = fun U ↦
        (1 - Real.exp (-linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U)) *
          (Real.exp (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U) - 1) := by
      funext U
      rw [congrFun hA_eq U]
      dsimp only [B_f]
      set x := linkMulDeltaAction su2GaugeCarrier.wilsonPlaq 1 (0, 0) su2NegOne U
      have hexp : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [show (1 - Real.exp (-x)) * (Real.exp x - 1) =
        Real.exp x - 1 - Real.exp (-x) * Real.exp x + Real.exp (-x) by ring]
    have hsum := WilsonTimeSymmetries4D.ymExpect4D_add SU2Group hs 1 (cube4 2) hA_c hB_c
    rw [hAB_eq, hB0, add_zero] at hsum
    have hpos := (su2_offDiag_plaq_zero_vs_onDiag_shift_pos (L := 2) (by decide)).2 one_ne_zero
    dsimp only [A_f] at hsum
    linarith

/-- **P5b (Refutes `Forged2`):** Relaxing `2 ≤ β` to `0 ≤ β` in
    `smallField_evenBox_plaqDeficit_and_stress_secondMoment_bound` fails at `β = 1` on
    `SUNGroup 2` (`M = 2 = 2 * 1`): `C_mom * (log 1)^2 / 1^2 = 0` for all `C_mom`, while
    `0 < ymExpect4D ... ((1 - plaqCubeCellField ... 0)^2)`. -/
theorem p5b_forged2_countermodel :
    (0 : ℝ) ≤ 1 ∧
    (∀ C_mom : ℝ, C_mom * (Real.log 1) ^ 2 / (1 : ℝ) ^ 2 = 0) ∧
    0 < ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 1 (cube4 2)
      (fun U ↦
        (1 - plaqCubeCellField (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 0 U) ^ 2) := by
  refine ⟨zero_le_one, fun C_mom ↦ by rw [Real.log_one]; norm_num, ?_⟩
  let F₂ := sunFaithfulGaugeCarrier 2 (by decide)
  have hs : Continuous F₂.wilsonPlaq := F₂.continuous_wilsonPlaq
  let μ := linkHaar4D (SUNGroup 2) (cube4 2)
  have _ : μ.IsOpenPosMeasure := by
    dsimp only [μ]
    unfold linkHaar4D
    infer_instance
  let H : (Link4D (cube4 2) → SUNGroup 2) → ℝ := fun U ↦
    wilsonBoltzmann4D F₂.wilsonPlaq 1 U * (1 - plaqCubeCellField F₂.wilsonPlaq 0 U) ^ 2
  have hH_cont : Continuous H :=
    (continuous_wilsonBoltzmann4D (SUNGroup 2) hs 1).mul
      ((continuous_const.sub (continuous_plaqCubeCellField hs 0)).pow 2)
  have hH_nn : ∀ U, 0 ≤ H U := fun U ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  let gNeg : SUNGroup 2 := ⟨su2NegOne.1, su2NegOne.2⟩
  let U₀ : Link4D (cube4 2) → SUNGroup 2 := fun e ↦ if e = (0, 0) then gNeg else 1
  have hw_eq : F₂.wilsonPlaq = charPlaq (SUNGroup 2) F₂.rep := rfl
  have hs_one : F₂.wilsonPlaq 1 = 2 := by
    rw [hw_eq]
    simpa using charPlaq_one_dim F₂.rep
  have hs_neg : F₂.wilsonPlaq gNeg = -2 := by
    change (Matrix.trace (gNeg.1.1 : Matrix (Fin 2) (Fin 2) ℂ)).re = -2
    have hm : (gNeg.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := su2NegOne_val
    rw [hm]
    simp
  have hhol_f0 : plaquetteHolonomy4D U₀ (0, ⟨(0, 1), by decide⟩) = gNeg := by
    have h2 : (shiftSite4D (0 : Site4D (cube4 2)) 0, (1 : Fin 4)) ≠ (0, 0) :=
      fun h ↦ absurd (Prod.ext_iff.mp h).2 (by decide)
    have h3 : (shiftSite4D (0 : Site4D (cube4 2)) 1, (0 : Fin 4)) ≠ (0, 0) := by
      intro h
      have hs0 : shiftSite4D (0 : Site4D (cube4 2)) 1 1 = (0 : Site4D (cube4 2)) 1 :=
        congrFun (Prod.ext_iff.mp h).1 1
      exact absurd hs0 (by decide)
    have h4 : ((0 : Site4D (cube4 2)), (1 : Fin 4)) ≠ (0, 0) :=
      fun h ↦ absurd (Prod.ext_iff.mp h).2 (by decide)
    unfold plaquetteHolonomy4D U₀
    simp only [h2, h3, h4, ↓reduceIte, mul_one, inv_one]
  have hdef_pos : 0 < 1 - plaqCubeCellField F₂.wilsonPlaq 0 U₀ := by
    have hsum_eq : 1 - plaqCubeCellField F₂.wilsonPlaq 0 U₀ =
        (∑ f : CubeFace4D,
          ((2 : ℝ) - F₂.wilsonPlaq (plaquetteHolonomy4D U₀ (cubeShiftSite 0 f.1.1, f.1.2)))) /
          48 := by
      unfold plaqCubeCellField
      rw [hs_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
        nsmul_eq_mul]
      push_cast
      ring
    rw [hsum_eq]
    refine div_pos ?_ (by norm_num)
    let f₀ : CubeFace4D := ⟨(fun _ ↦ false, ⟨(0, 1), by decide⟩), ⟨rfl, rfl⟩⟩
    have hcs0 : cubeShiftSite (0 : Site4D (cube4 2)) (fun _ ↦ false) = 0 := by
      ext ν; unfold cubeShiftSite; simp
    have hf0_val : (2 : ℝ) -
        F₂.wilsonPlaq (plaquetteHolonomy4D U₀ (cubeShiftSite 0 f₀.1.1, f₀.1.2)) = 4 := by
      change (2 : ℝ) - F₂.wilsonPlaq
        (plaquetteHolonomy4D U₀ (cubeShiftSite 0 (fun _ ↦ false), ⟨(0, 1), by decide⟩)) = 4
      rw [hcs0, hhol_f0, hs_neg]
      norm_num
    have hterm_nn : ∀ f : CubeFace4D,
        0 ≤ (2 : ℝ) - F₂.wilsonPlaq (plaquetteHolonomy4D U₀ (cubeShiftSite 0 f.1.1, f.1.2)) :=
      fun f ↦ by
        have hb : |F₂.wilsonPlaq (plaquetteHolonomy4D U₀ (cubeShiftSite 0 f.1.1, f.1.2))| ≤ 2 := by
          rw [hw_eq]
          simpa using abs_charPlaq_le_dim (SUNGroup 2) F₂.rep
            (plaquetteHolonomy4D U₀ (cubeShiftSite 0 f.1.1, f.1.2))
        linarith [(abs_le.mp hb).2]
    have hle := Finset.single_le_sum
      (f := fun f : CubeFace4D ↦
        (2 : ℝ) - F₂.wilsonPlaq (plaquetteHolonomy4D U₀ (cubeShiftSite 0 f.1.1, f.1.2)))
      (fun f _ ↦ hterm_nn f) (Finset.mem_univ f₀)
    linarith
  have hH_pos0 : 0 < H U₀ := mul_pos (Real.exp_pos _) (sq_pos_of_pos hdef_pos)
  let O_set : Set (Link4D (cube4 2) → SUNGroup 2) := {U | H U₀ / 2 < H U}
  have hO_open : IsOpen O_set := isOpen_lt continuous_const hH_cont
  have hμO : 0 < μ O_set := hO_open.measure_pos μ ⟨U₀, by change H U₀ / 2 < H U₀; linarith⟩
  have hm_real : 0 < μ.real O_set := ENNReal.toReal_pos hμO.ne' (measure_ne_top μ O_set)
  have hH_int : Integrable H μ :=
    hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlow1 : (H U₀ / 2) * μ.real O_set ≤ ∫ U in O_set, H U ∂μ :=
    setIntegral_ge_of_const_le_real hO_open.measurableSet (measure_ne_top μ O_set)
      (fun U hU ↦ le_of_lt hU) hH_int.integrableOn
  have hlow2 : ∫ U in O_set, H U ∂μ ≤ ∫ U, H U ∂μ :=
    setIntegral_le_integral hH_int (Filter.Eventually.of_forall hH_nn)
  have hint_pos : 0 < ∫ U, H U ∂μ :=
    lt_of_lt_of_le (mul_pos (half_pos hH_pos0) hm_real) (hlow1.trans hlow2)
  unfold ymExpect4D
  exact div_pos hint_pos (wilsonPartition4D_pos (SUNGroup 2) hs 1 (cube4 2))

/-- **P5c (Refutes `Forged3`):** Relaxing `euclidNormSq4 (p - q) ≤ ρ ^ 2` to
    `0 ≤ euclidNormSq4 (p - q)` in `gball_cellLip_of_torusL1Dist_physGrad` fails at `M = 16`,
    `a_sp = 1`, `ρ = 1 / 4`, `p = ![(6 : ℝ), 0, 0, 0]`, `q = 0` (`torusL1Dist ≥ 6 > 5`). -/
theorem p5c_forged3_countermodel :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 4 ∧
    0 ≤ euclidNormSq4 (![(6 : ℝ), 0, 0, 0] - (0 : Spacetime4)) ∧
    ¬ ((torusL1Dist 16
          (idxSite (cube4 16) (fun μ ↦ ⌊![(6 : ℝ), 0, 0, 0] μ / (1 : ℝ)⌋))
          (idxSite (cube4 16) (fun μ ↦ ⌊(0 : Spacetime4) μ / (1 : ℝ)⌋)) : ℝ) * 1 ≤
        4 * (1 / 4 : ℝ) + 4 * 1) := by
  have hnn : 0 ≤ euclidNormSq4 (![(6 : ℝ), 0, 0, 0] - (0 : Spacetime4)) := by
    rw [euclidNormSq4_eq]
    positivity
  refine ⟨zero_lt_one, by norm_num, hnn, ?_⟩
  have hterm0 : torusCoordDist 16
      (idxSite (cube4 16) (fun μ ↦ ⌊![(6 : ℝ), 0, 0, 0] μ / (1 : ℝ)⌋) 0)
      (idxSite (cube4 16) (fun μ ↦ ⌊(0 : Spacetime4) μ / (1 : ℝ)⌋) 0) = 6 := by
    have hfl6 : ⌊(6 : ℝ) / (1 : ℝ)⌋ = 6 := by norm_num
    have hfl0 : ⌊(0 : ℝ) / (1 : ℝ)⌋ = 0 := by norm_num
    change torusCoordDist 16 ((⌊![(6 : ℝ), 0, 0, 0] 0 / (1 : ℝ)⌋ : ℤ) : ZMod 16)
      ((⌊(0 : Spacetime4) 0 / (1 : ℝ)⌋ : ℤ) : ZMod 16) = 6
    dsimp only [Matrix.cons_val_zero, Pi.zero_apply]
    rw [hfl6, hfl0]
    decide
  have hge6 : 6 ≤ torusL1Dist 16
      (idxSite (cube4 16) (fun μ ↦ ⌊![(6 : ℝ), 0, 0, 0] μ / (1 : ℝ)⌋))
      (idxSite (cube4 16) (fun μ ↦ ⌊(0 : Spacetime4) μ / (1 : ℝ)⌋)) := by
    rw [← hterm0]
    unfold torusL1Dist
    exact Finset.single_le_sum
      (f := fun μ : Fin 4 ↦ torusCoordDist 16
        (idxSite (cube4 16) (fun ν ↦ ⌊![(6 : ℝ), 0, 0, 0] ν / (1 : ℝ)⌋) μ)
        (idxSite (cube4 16) (fun ν ↦ ⌊(0 : Spacetime4) ν / (1 : ℝ)⌋) μ))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))
  have hcast : (6 : ℝ) ≤ (torusL1Dist 16
      (idxSite (cube4 16) (fun μ ↦ ⌊![(6 : ℝ), 0, 0, 0] μ / (1 : ℝ)⌋))
      (idxSite (cube4 16) (fun μ ↦ ⌊(0 : Spacetime4) μ / (1 : ℝ)⌋)) : ℝ) := by
    exact_mod_cast hge6
  linarith

/-- **P5d (Refutes `Forged4`):** Relaxing `0 < δ` to `0 ≤ δ` in
    `uvAnnulusRadius_eventually_ge_rung_and_combesThomas_weibull` fails at `δ = 0` (`ℓ_conf = 1`,
    `M₁ = 1`): `uvAnnulusRadius 0 (twoLoopSpacing 1 1 m) = 0` for every `m : ℕ`. -/
theorem p5d_forged4_countermodel :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧
    (∀ m : ℕ, uvAnnulusRadius 0 (twoLoopSpacing 1 1 m) = 0) ∧
    ¬ (∀ᶠ m : ℕ in atTop,
        1 ≤ uvAnnulusRadius 0 (twoLoopSpacing 1 1 m) ∧
        m ≤ uvAnnulusRadius 0 (twoLoopSpacing 1 1 m)) := by
  have hz : ∀ m : ℕ, uvAnnulusRadius 0 (twoLoopSpacing 1 1 m) = 0 := fun m ↦ by
    unfold uvAnnulusRadius
    simp
  refine ⟨zero_lt_one, le_rfl, hz, fun hev ↦ ?_⟩
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  have h1 := (hN₀ N₀ le_rfl).1
  rw [hz N₀] at h1
  omega

end

end Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DProbe
