/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

/-!
# Positive Probe for `Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D` (`K1`–`K6`)

Exercises all four theorem families (`BCOW1`–`BCOW4`) plus concrete `SU2Group` & countermodel
checks:
* `K1`: `BCOW1b` + `BCOW1c` symmetric-pair `ballCondExpect` dipole (`deg = 1`) and octupole
  (`deg = 3`) shell vanishing + constant-`1` odd-degree Taylor drop.
* `K2`: `BCOW2a` + `BCOW2b` + `ymExpect4D_cauchy_schwarz_sq` multi-point Haar link-variation
  identity and off-diagonal spectator contact cancellation.
* `K3`: `BCOW3a` + `BCOW3b` unitary representation entry/character bounds on `SU2Group` and
  non-scalar `hB_sub` discharge from `IsPolyRenormTower4D`.
* `K4`: `BCOW4e` crown route from the 38-conjunct
  `Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp`.
* `K5`: Kernel-compiled countermodels for `Forged1` (`Even deg` quadratic shell sum `= 2 ≠ 0`) and
  `Forged4` (dipole `F v = v 0` without `F (-v) = F v` has odd-dropped error `1 > 0`).

## What this file does not prove
`(UNB)`, `hoffB`, `hseq`, `hmgf`, cold boxes, and the four-dimensional continuum Yang–Mills mass
gap are not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4DProbe

open Filter Set Topology MeasureTheory Finset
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
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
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
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

noncomputable section

/-- `K1`: `BCOW1b` + `BCOW1c` odd-degree (`deg = 1, 3`) shell vanishing & odd-Taylor drop. -/
theorem k1_ballCondExpect_oddShell_zero_and_even_drop
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β a : ℝ) {M r_pair : ℕ} [NeZero M]
    (σ₀ : Site4D (cube4 M))
    (φ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (W : Link4D (cube4 M) → G)
    (S : Finset (Fin 4 → ℤ)) (hS_sym : ∀ k ∈ S, -k ∈ S)
    (F : Spacetime4 → ℂ) (S_jet : Finset (Fin 4 → ℕ)) (c : (Fin 4 → ℕ) → ℂ)
    {v : Spacetime4} {B_rem : ℝ} (hEven : F (-v) = F v)
    (h_pos : ‖F v - ∑ α ∈ S_jet, c α * (monom4D α v : ℂ)‖ ≤ B_rem)
    (h_neg : ‖F (-v) - ∑ α ∈ S_jet, c α * (monom4D α (-v) : ℂ)‖ ≤ B_rem) :
    (∀ α : Fin 4 → ℕ, deg4D α = 1 →
      ∑ k ∈ S,
        ballCondExpect G s β M r_pair σ₀
          (fun U ↦ φ (σ₀ + idxSite (cube4 M) k) U * φ (σ₀ - idxSite (cube4 M) k) U) W *
          monom4D α (fun μ ↦ (k μ : ℝ) * a) = 0) ∧
    (∀ α : Fin 4 → ℕ, deg4D α = 3 →
      ∑ k ∈ S,
        ballCondExpect G s β M r_pair σ₀
          (fun U ↦ φ (σ₀ + idxSite (cube4 M) k) U * φ (σ₀ - idxSite (cube4 M) k) U) W *
          monom4D α (fun μ ↦ (k μ : ℝ) * a) = 0) ∧
    ‖F v - ∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c α * (monom4D α v : ℂ)‖ ≤ B_rem := by
  have hb := (ballCondExpect_diagPair_even_and_oddShell_eq_zero G s β
    (r_pair := r_pair) σ₀ φ W).2 S hS_sym a
  exact ⟨fun α h1 ↦ hb α ⟨0, by omega⟩,
    fun α h3 ↦ hb α ⟨1, by omega⟩,
    even_kernel_odd_taylor_drop_preserves_bound F S_jet c hEven h_pos h_neg⟩

/-- `K2`: `BCOW2a` + `BCOW2b` multi-point SD identity & off-diagonal spectator contact vanishing. -/
theorem k2_multipoint_sd_and_offDiag_contact_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M r_sd r_chan r_ord : ℕ} [NeZero M] {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (ha_small : ((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) * a ≤ δ)
    (hbox : 2 * δ ≤ (M : ℝ) * a)
    (i₀ : Fin (r_ord + 2))
    (Φ : Fin (r_ord + 2) → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hΦ_cont : ∀ (j : Fin (r_ord + 2)) (x : Site4D (cube4 M)), Continuous (Φ j x))
    (hΦ_loc : ∀ (j : Fin (r_ord + 2)) (z : Site4D (cube4 M))
      (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_chan z e.1 → U₁ e = U₂ e) →
      Φ j z U₁ = Φ j z U₂)
    {ι : Type*} [Fintype ι]
    (e_at : ι → Site4D (cube4 M) → Link4D (cube4 M))
    (he_near : ∀ (α : ι) (x : Site4D (cube4 M)), SiteNear4D (cube4 M) r_sd x (e_at α x).1)
    (g_step : ι → G)
    (K_pre : ι → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hK_cont : ∀ (α : ι) (x : Site4D (cube4 M)), Continuous (K_pre α x))
    {y : SpacetimeN (r_ord + 2)}
    (hy_sh : y ∈ offDiagShell4D (r_ord + 2) δ)
    (hy_bl : y ∈ ballN (r_ord + 2) ((M : ℝ) * a / 4)) :
    let z := fun j ↦ idxSite (cube4 M) (cellIdx a (r_ord + 2) y j)
    (∀ U : Link4D (cube4 M) → G,
      spectatorLinkContactOp s β i₀ Φ e_at g_step K_pre z U = 0) ∧
    ymExpect4D G s β (cube4 M)
      (fun U ↦
        localFiniteStepSDOp s β e_at g_step K_pre (z i₀) U *
          (∏ j ∈ Finset.univ.erase i₀, Φ j (z j) U) +
        spectatorLinkContactOp s β i₀ Φ e_at g_step K_pre z U) = 0 := by
  intro z
  exact ⟨fun U ↦ spectatorLinkContactOp_eq_zero_of_offDiag_sep s β ha hδ ha_small hbox
      i₀ Φ hΦ_loc e_at he_near g_step K_pre hy_sh hy_bl U,
    ymExpect4D_multipoint_sd_plus_spectatorContact_eq_zero hs β i₀ Φ hΦ_cont
      e_at g_step K_pre hK_cont z⟩

/-- `K3`: `BCOW3a` + `BCOW3b` unitary loop bounds & non-scalar `hB_sub` under
    `IsPolyRenormTower4D`. -/
theorem k3_unitary_loop_and_nonScalar_subExp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf c : ℝ} (hℓ : 0 < ℓ_conf) (hc : 0 < c)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (hpoly : IsPolyRenormTower4D (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ)
      ℓ_conf M₁ base)
    (g : G) (α : FullChannelIdx4D) :
    have : ∀ r : ℕ, NeZero (twoLoopTorusSide M₁ K r) := fun r ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K r).ne'⟩
    let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base
    ‖L.carrier.rep.char g‖ ≤ (L.repDim : ℝ) ∧
    (∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m) ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) := by
  have : ∀ r : ℕ, NeZero (twoLoopTorusSide M₁ K r) := fun r ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K r).ne'⟩
  intro _ base_rl
  exact ⟨(norm_unitary_entry_and_char_le L.carrier.rep g).2,
    idc_nonScalar_hB_sub_of_loopSup L F_faith hℓ M₁ β_cross δβ K base p_uv hpoly α hc⟩

/-- `K4`: `BCOW4e` crown route from `Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp`. -/
theorem k4_route_from_minimalCore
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
    (hlayer3B_mc : Layer3BIdentityCoverMinimalCoreAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_minimalCore L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hlayer3B_mc

/-- `K5`: Compiled countermodels for `Forged1` (even-degree shell sum `= 2 ≠ 0`) and `Forged4`
    (dipole `F v = v 0` without `F (-v) = F v` has odd-dropped error `1 > 0`). -/
theorem k5_compiled_countermodels_for_forged1_and_forged4 :
    (let k_pos : Fin 4 → ℤ := ![1, 0, 0, 0]
     let k_neg : Fin 4 → ℤ := ![-1, 0, 0, 0]
     let S : Finset (Fin 4 → ℤ) := {k_pos, k_neg}
     let α₂ : Fin 4 → ℕ := ![2, 0, 0, 0]
     Even (deg4D α₂) ∧
     ∑ k ∈ S, (1 : ℝ) * monom4D α₂ (fun μ ↦ (k μ : ℝ) * 1) = 2) ∧
    (let F : Spacetime4 → ℂ := fun w ↦ (w 0 : ℂ)
     let α₁ : Fin 4 → ℕ := ![1, 0, 0, 0]
     let S_jet : Finset (Fin 4 → ℕ) := {α₁}
     let v₀ : Spacetime4 := ![1, 0, 0, 0]
     ‖F v₀ - ∑ α ∈ S_jet, (1 : ℂ) * (monom4D α v₀ : ℂ)‖ ≤ 0 ∧
     ‖F (-v₀) - ∑ α ∈ S_jet, (1 : ℂ) * (monom4D α (-v₀) : ℂ)‖ ≤ 0 ∧
     ‖F v₀ - ∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0),
       (1 : ℂ) * (monom4D α v₀ : ℂ)‖ = 1) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    simp [deg4D, Fin.sum_univ_four]
  · have hne : (![1, 0, 0, 0] : Fin 4 → ℤ) ≠ ![-1, 0, 0, 0] := by
      intro h
      have h0 := congrFun h 0
      norm_num at h0
    rw [Finset.sum_pair hne]
    simp [monom4D, Fin.prod_univ_four]
    norm_num
  · simp [monom4D, Fin.prod_univ_four]
  · simp [monom4D, Fin.prod_univ_four]
  · have hmod : ¬ deg4D (![1, 0, 0, 0] : Fin 4 → ℕ) % 2 = 0 := by
      simp [deg4D, Fin.sum_univ_four]
    rw [Finset.filter_singleton, ite_eq_right hmod]
    simp

end

end Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4DProbe
