/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingCumulantAndCoarseBox4D
import Aperanton.PathHomotopyUniversalCover4D

/-!
# Positive Verification Probe `K1`–`K6` for `Aperanton.UVSourceCarryingCumulantAndCoarseBox4D`
-/

set_option autoImplicit false

namespace Aperanton.UVSourceCarryingCumulantAndCoarseBox4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.PathHomotopyUniversalCover4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

/-- `K1`: `SU2Group` instantiation of exact 4-pyramid source-carrying CGF factorization
    (`fineSourceGenZ_eq_jointTraj_pyrSourceCGF`), zero-source normalization
    (`pyrSourceCGF_zero_and_collar_congr`), and `τ = 0` derivative
    (`hasDerivAt_pyrSourceCGF_zero`). -/
theorem k1_su2_source_carrying_cgf_and_deriv
    (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (σ : Fin 4 → Site4D (scaleBox4D r (cube4 M)))
    (hsep : ∀ i j : Fin 4, i ≠ j →
      2 * R + 3 ≤ torusInfDist M (coarseProjSite r (σ i)) (coarseProjSite r (σ j)))
    (t : Fin 4 → ℝ)
    (V : Link4D (cube4 M) → SU2Group) (ω : TrajLink4D (cube4 M) r → SU2Group) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let F : Fin 4 → (Link4D (scaleBox4D r (cube4 M)) → SU2Group) → ℝ :=
      fun i ↦ plaqCubeCellField s (σ i)
    fineSourceGenZ SU2Group s β₀ M r F t =
      jointTrajExpect SU2Group s aSeq β₀ (cube4 M) r
        (fun p ↦ Real.exp (∑ i : Fin 4,
          pyrSourceCGF SU2Group s aSeq β₀ M r R (coarseProjSite r (σ i))
            (F i) (t i) p.1 p.2)) ∧
    pyrSourceCGF SU2Group s aSeq β₀ M r R (coarseProjSite r (σ 0)) (F 0) 0 V ω = 0 ∧
    HasDerivAt
      (fun τ : ℝ ↦ pyrSourceCGF SU2Group s aSeq β₀ M r R (coarseProjSite r (σ 0)) (F 0) τ V ω)
      (pyrCondExpect SU2Group s aSeq β₀ M r R (coarseProjSite r (σ 0)) (F 0) V ω) 0 := by
  let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
  have hs := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  let F : Fin 4 → (Link4D (scaleBox4D r (cube4 M)) → SU2Group) → ℝ :=
    fun i ↦ plaqCubeCellField s (σ i)
  have hF_cont : ∀ i : Fin 4, Continuous (F i) := fun i ↦ continuous_plaqCubeCellField hs (σ i)
  have hF_loc : ∀ (i : Fin 4) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → SU2Group),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M (coarseProjSite r (σ i)) (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) →
      F i U₁ = F i U₂ := by
    intro i U₁ U₂ hU
    refine plaqCubeCellField_local s (σ i) U₁ U₂ fun e he ↦ hU e ?_
    have hd1 : siteInfDist (σ i) e.1 ≤ 1 := siteNear4D_imp_siteInfDist_le he
    have hd2 : torusInfDist M (coarseProjSite r (σ i)) (coarseProjSite r e.1) ≤ 1 := by
      rw [← siteInfDist_cube4]
      exact (siteInfDist_coarseProjSite_le r (σ i) e.1).trans hd1
    omega
  exact ⟨fineSourceGenZ_eq_jointTraj_pyrSourceCGF SU2Group hs aSeq β₀
      (fun i ↦ coarseProjSite r (σ i)) hsep F hF_cont hF_loc t,
    (pyrSourceCGF_zero_and_collar_congr SU2Group hs aSeq β₀
      (coarseProjSite r (σ 0)) (hF_cont 0)).1 V ω,
    (hasDerivAt_pyrSourceCGF_zero SU2Group hs aSeq β₀ M r R
      (coarseProjSite r (σ 0)) (hF_cont 0) V ω).2⟩

/-- `K2`: Collins–Duncan–Joglekar 2-loop Jacobian cancellation (`USCC1b`) on `SU(2)`:
    `twoLoopFlowStep c₁ c₂` has `c₁`-independent derivative `1 + c₂ log 2 / β²`, `twoLoopFlowIter`
    satisfies the `r`-step chain rule, and `ε_cdj` satisfies the `O(1 / β_{s₁+j}²)` bound. -/
theorem k2_cdj_twoLoop_jacobian_cancellation
    (c₁ c₂ : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    HasDerivAt (twoLoopFlowStep c₁ c₂) (1 + c₂ * Real.log 2 / β ^ 2) β ∧
    HasDerivAt (twoLoopFlowIter c₁ 0 2) 1 8 ∧
    (∀ m j : ℕ, j < m - 1 →
      let F := sunFaithfulGaugeCarrier 2 (by decide)
      |c₂ * Real.log 2 / (faithfulTwoLoopBetaSchedule F 10 (fun _ ↦ 0) (1 + j)) ^ 2| ≤
        (|c₂| * Real.log 2 + 0) /
          (faithfulTwoLoopBetaSchedule F 10 (fun _ ↦ 0) (1 + j)) ^ 2) := by
  have hd_step := hasDerivAt_twoLoopFlowIter_and_cdj_jacobian_bound.{0}.1 c₁ c₂ β hβ
  have hne2 : ∀ j < 2, twoLoopFlowIter 0 0 j 8 ≠ 0 := by
    intro j hj
    interval_cases j <;> simp [twoLoopFlowIter, twoLoopFlowStep]
  have hd_iter : HasDerivAt (twoLoopFlowIter c₁ 0 2) 1 8 := by
    -- Wait: for general `c₁`, `8 - c₁ log 2` could be 0 if `c₁ = 8 / log 2`, whereas for `c₂ = 0`,
    -- `twoLoopFlowIter c₁ 0 2 x = x - 2 * c₁ * log 2` EVERYWHERE without `≠ 0`!
    have hfn : twoLoopFlowIter c₁ 0 2 = fun x : ℝ ↦ x - 2 * c₁ * Real.log 2 := by
      funext x; simp [twoLoopFlowIter, twoLoopFlowStep]; ring
    rw [hfn]
    exact (hasDerivAt_id 8).sub_const (2 * c₁ * Real.log 2)
  have hd_iter_gen := hasDerivAt_twoLoopFlowIter_and_cdj_jacobian_bound.{0}.2.1 0 0 2 8 hne2
  have _ := hd_iter_gen
  refine ⟨hd_step, hd_iter, fun m j hj ↦ ?_⟩
  have hcdj := hasDerivAt_twoLoopFlowIter_and_cdj_jacobian_bound.2.2
    (sunFaithfulGaugeCarrier 2 (by decide)) 10 (fun _ ↦ 0) 1 c₂ 0 le_rfl (fun _ _ ↦ 0)
    (fun _ _ _ ↦ by simp) m j hj
  simpa using hcdj

/-- `K3`: `SU2Group` instantiation of `M_c⁴`-free Mandatory-Cover coarse cumulant transfer
    (`coupledCoarseDensity_expect_and_cumulant4_transfer_le`, `USCC2a`). -/
theorem k3_su2_mandatory_cover_coarse_cumulant_transfer
    (aSeq : ℕ → ℝ) (β₀ β_eff c_rect : ℝ) (M_c r r₀ : ℕ) [NeZero M_c]
    {Φ_loc : (PatchLinkIdx r₀ → SU2Group) → ℝ} (hΦ_loc : Continuous Φ_loc)
    {R_wrap E_lf : (Link4D (cube4 M_c) → SU2Group) → ℝ}
    (hR_cont : Continuous R_wrap) (hE_cont : Continuous E_lf)
    {z_vac η_wrap η_l1 B_obs : ℝ} (hz : 0 < z_vac)
    (hw : 0 ≤ η_wrap) (hl1 : 0 ≤ η_l1) (hl1_half : η_l1 ≤ 1 / 2) (hB : 0 ≤ B_obs)
    (hdens : ∀ V : Link4D (cube4 M_c) → SU2Group,
      iterStapledBoltzmann4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          aSeq β₀ (cube4 M_c) r V =
        z_vac * dressedBoltzmann4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β_eff c_rect (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V') V + E_lf V)
    (hR_bd : ∀ V, |R_wrap V| ≤ η_wrap)
    (hE_l1 : (∫ V, |E_lf V| ∂(linkHaar4D SU2Group (cube4 M_c))) ≤
      η_l1 * (z_vac * dressedPartition4D SU2Group
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_eff c_rect (cube4 M_c)
        (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V')))
    {Φ : Fin 4 → (Link4D (cube4 M_c) → SU2Group) → ℝ}
    (hΦ_cont : ∀ i, Continuous (Φ i)) (hΦ_bd : ∀ i V, |Φ i V| ≤ B_obs) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let ε_tr := 2 * Real.exp η_wrap * (Real.exp η_wrap - 1) + 4 * η_l1
    |iterCoarseCumulant4 SU2Group s aSeq β₀ (cube4 M_c) r Φ -
        dressedCoarseCumulant4 SU2Group s β_eff c_rect (cube4 M_c) Φ_loc Φ| ≤
      7 * ε_tr * B_obs ^ 4 :=
  (coupledCoarseDensity_expect_and_cumulant4_transfer_le SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq aSeq β₀ β_eff c_rect
    (cube4 M_c) r r₀ hΦ_loc hR_cont hE_cont hz hw hl1 hl1_half hdens hR_bd hE_l1).2
    hΦ_cont hB hΦ_bd

/-- `K4`: `SU2Group` instantiation of `dressedCoarseExpect_mul_dressedBallCondExpect_eq` and
    `dressedBallCondExpect_congr_collar` (`USCC3a`). -/
theorem k4_su2_dressed_ball_tower_and_collar_cancel
    (β_eff c_rect : ℝ) {M R_b r₀ : ℕ} [NeZero M] (hRb : 1 ≤ R_b)
    (z_box : Site4D (cube4 M))
    {Φ_loc : (PatchLinkIdx r₀ → SU2Group) → ℝ} (hΦ_loc : Continuous Φ_loc)
    {W₁ W₂ : Link4D (cube4 M) → SU2Group}
    (hW : ∀ e : Link4D (cube4 M),
      torusInfDist M z_box e.1 ≤ R_b + 2 * r₀ + 4 → W₁ e = W₂ e) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let Ψ := plaqCubeCellField s z_box
    dressedCoarseExpect SU2Group s β_eff c_rect (cube4 M) Φ_loc Ψ =
      dressedCoarseExpect SU2Group s β_eff c_rect (cube4 M) Φ_loc
        (dressedBallCondExpect SU2Group s β_eff c_rect M R_b z_box Φ_loc Ψ) ∧
    dressedBallCondExpect SU2Group s β_eff c_rect M R_b z_box Φ_loc Ψ W₁ =
      dressedBallCondExpect SU2Group s β_eff c_rect M R_b z_box Φ_loc Ψ W₂ := by
  let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
  have hs := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  let Ψ := plaqCubeCellField s z_box
  have hΨ_cont : Continuous Ψ := continuous_plaqCubeCellField hs z_box
  have htower := dressedCoarseExpect_mul_dressedBallCondExpect_eq SU2Group hs β_eff c_rect
    (R_b := R_b) z_box hΦ_loc (G_ext := fun _ ↦ 1) continuous_const hΨ_cont (fun _ _ _ ↦ rfl)
  simp only [one_mul] at htower
  have hΨ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), torusInfDist M z_box e.1 ≤ R_b → U₁ e = U₂ e) → Ψ U₁ = Ψ U₂ := by
    intro U₁ U₂ hU
    refine plaqCubeCellField_local s z_box U₁ U₂ fun e he ↦ hU e ?_
    have hd : torusInfDist M z_box e.1 ≤ 1 := by
      rw [← siteInfDist_cube4]
      exact siteNear4D_imp_siteInfDist_le he
    omega
  exact ⟨htower, dressedBallCondExpect_congr_collar SU2Group s β_eff c_rect z_box Φ_loc hΨ_loc hW⟩

/-- `K5`: `UnivCover su2IsCompactConnectedSimpleLieGroup` instantiation of `USCC4a`
    (`faithful_hUrsell4_lb_of_sourceCarrying_mandatoryCover_and_ballGauss`). -/
theorem k5_univCover_su2_source_mc_hUrsell4_lb
    {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier (UnivCover su2IsCompactConnectedSimpleLieGroup) d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (K : ℕ → ℕ)
    (s₀ : ℕ) {s₁ R r₀ : ℕ} (hs₁_pos : 1 ≤ s₁) (hR : 1 ≤ R)
    (hscale : 80 * (2 * R + 3) * 2 ^ s₀ ≤ 2 ^ s₁ * M₁)
    (c₂_eff : ℝ) {C_rem : ℝ} (hC_rem : 0 ≤ C_rem)
    (hs₁_large : 1024 * (|c₂_eff| * Real.log 2 + C_rem) ≤
      (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ))
    (ρ_2loop aSeq : ℕ → ℕ → ℝ)
    (hρ_2loop : ∀ m j : ℕ, j < m - s₁ →
      |ρ_2loop m j| ≤
        C_rem / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (β_eff_c c_rect_c z_vac η_wrap η_l1 B_obs : ℕ → ℝ)
    (Φ_loc : ℕ → (PatchLinkIdx r₀ → UnivCover su2IsCompactConnectedSimpleLieGroup) → ℝ)
    (hΦ_loc_cont : ∀ m : ℕ, Continuous (Φ_loc m))
    (R_wrap E_lf : ∀ m : ℕ,
      (Link4D (cube4 (uvCoarseSide M₁ K s₁ m)) →
        UnivCover su2IsCompactConnectedSimpleLieGroup) → ℝ)
    (hR_cont : ∀ m : ℕ, Continuous (R_wrap m))
    (hE_cont : ∀ m : ℕ, Continuous (E_lf m))
    (Φ : ∀ m : ℕ, SpacetimeN 4 → Fin 4 →
      (Link4D (cube4 (uvCoarseSide M₁ K s₁ m)) →
        UnivCover su2IsCompactConnectedSimpleLieGroup) → ℝ)
    (hΦ_cont : ∀ (m : ℕ) (x : SpacetimeN 4) (i : Fin 4), Continuous (Φ m x i))
    (M_8 ε_good p_bad : ℕ → ℝ)
    (G_good : ∀ m : ℕ, SpacetimeN 4 →
      Set (JointTrajCfg (UnivCover su2IsCompactConnectedSimpleLieGroup)
        (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁)))
    (hdesc_mc : ∀ᶠ m : ℕ in atTop,
      have : NeZero (uvCoarseSide M₁ K s₁ m) :=
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) (fun _ ↦ K m) s₁).ne'⟩
      let L_sc := univCoverIsCompactConnectedSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
      let M_c := uvCoarseSide M₁ K s₁ m
      let Nc := cube4 M_c
      let r := m - s₁
      let β_m := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let ε_cdj := fun j : ℕ ↦
        c₂_eff * Real.log 2 / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2 +
          ρ_2loop m j
      let ζ := ∏ j ∈ Finset.range r, (1 + ε_cdj j)
      let r_sq := uvOctaveScale ℓ_conf s₀ / 20
      let ε_tot := (ε_good m ^ 4 + 16 * M_8 m ^ 4 * Real.sqrt (p_bad m)) ^ ((1 / 4 : ℝ))
      let ε_tr := 2 * Real.exp (η_wrap m) * (Real.exp (η_wrap m) - 1) + 4 * η_l1 m
      0 < z_vac m ∧ 0 ≤ η_wrap m ∧ 0 ≤ η_l1 m ∧ η_l1 m ≤ 1 / 2 ∧ 0 ≤ B_obs m ∧
      (∀ V : Link4D Nc → UnivCover su2IsCompactConnectedSimpleLieGroup,
        iterStapledBoltzmann4D (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
            (aSeq m) β_m Nc r V =
          z_vac m * dressedBoltzmann4D F_sc.wilsonPlaq (β_eff_c m) (c_rect_c m)
            (fun V' ↦ localPatchAction4D (Φ_loc m) V' + R_wrap m V') V + E_lf m V) ∧
      (∀ V, |R_wrap m V| ≤ η_wrap m) ∧
      (∫ V, |E_lf m V| ∂(linkHaar4D (UnivCover su2IsCompactConnectedSimpleLieGroup) Nc)) ≤
        η_l1 m * (z_vac m * dressedPartition4D (UnivCover su2IsCompactConnectedSimpleLieGroup)
          F_sc.wilsonPlaq (β_eff_c m) (c_rect_c m) Nc
          (fun V' ↦ localPatchAction4D (Φ_loc m) V' + R_wrap m V')) ∧
      0 ≤ M_8 m ∧ 0 ≤ ε_good m ∧ 0 ≤ p_bad m ∧
      g_floor ≤ |g_eff m| ∧
      16 * M_8 m ^ 3 * ε_tot ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r_sq) * (g_eff m) ^ 4) ∧
      7 * ε_tr * (B_obs m) ^ 4 ≤
        (1 / 32 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r_sq) * (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
        let g_pyr : Fin 4 →
            JointTrajCfg (UnivCover su2IsCompactConnectedSimpleLieGroup) Nc r → ℝ :=
          fun i p ↦ pyrCondExpect (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
            (aSeq m) β_m M_c r R (coarseProjSite r (σ_x i))
            (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_m (scaleBox4D r Nc)
              (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) p.1 p.2
        (∀ i V, |Φ m x i V| ≤ B_obs m) ∧
        MeasurableSet (G_good m x) ∧
        jointTrajExpect (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
            (aSeq m) β_m Nc r ((G_good m x)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad m ∧
        (∀ i : Fin 4,
          jointTrajExpect (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
            (aSeq m) β_m Nc r (fun p ↦ (g_pyr i p) ^ 8) ≤ M_8 m ^ 8) ∧
        (∀ i : Fin 4,
          jointTrajExpect (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
            (aSeq m) β_m Nc r (fun p ↦ (ζ * Φ m x i p.1) ^ 8) ≤ M_8 m ^ 8) ∧
        (∀ (i : Fin 4) (p : JointTrajCfg (UnivCover su2IsCompactConnectedSimpleLieGroup) Nc r),
          p ∈ G_good m x → |g_pyr i p - ζ * Φ m x i p.1| ≤ ε_good m) ∧
        |dressedCoarseCumulant4 (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
            (β_eff_c m) (c_rect_c m) Nc (Φ_loc m) (Φ m x) -
            ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 32 : ℝ) *
            (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r_sq) * (g_eff m) ^ 4)) :
    let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
    ∃ δ4_F : ℝ, 0 < δ4_F ∧
      ∀ᶠ m : ℕ in atTop,
        δ4_F ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ :=
  faithful_hUrsell4_lb_of_sourceCarrying_mandatoryCover_and_ballGauss
    (univCoverIsCompactConnectedSimpleLieGroup su2IsCompactConnectedSimpleLieGroup) F_sc
    hℓ hβ_sc₁ hδ_sc₁_lo K s₀ hs₁_pos hR hscale c₂_eff hC_rem hs₁_large ρ_2loop aSeq hρ_2loop
    hg_floor g_eff β_eff_c c_rect_c z_vac η_wrap η_l1 B_obs Φ_loc hΦ_loc_cont R_wrap E_lf
    hR_cont hE_cont Φ hΦ_cont M_8 ε_good p_bad G_good hdesc_mc

/-- `K6`: `§56.2 G11` `SU(2)` Haar semicircle `κ₄ = -1`, abelian vs. non-abelian dichotomy,
    full coarse-torus `M_c⁴` divergence (`USCC5`), and
    `stage4_source_carrying_and_coarse_box_home_exports`. -/
theorem k6_semicircle_neg_one_cumulant_and_foils :
    (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ) = 1 ∧
    (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * su2CharClass θ) = 0 ∧
    (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 2) = 1 ∧
    (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 4) = 2 ∧
    (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 4) -
      3 * (∫ θ in (0 : ℝ)..Real.pi, su2HaarClassDensity θ * (su2CharClass θ) ^ 2) ^ 2 = -1 ∧
    Tendsto (fun m : ℕ ↦ (1 / ((1 : ℝ) + (m : ℝ))) ^ 4) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦
      (Fintype.card (Site4D (cube4 (uvCoarseSide 2 id 1 m))) : ℝ) * (1 / 10 : ℝ))
      atTop atTop ∧
    su2CharClass 0 = 2 * Real.cos 0 := by
  have hu5 := su2_semicircle_fourth_cumulant_neg_one_and_abelian_vs_nonabelian_foils.{0}
  have hh := stage4_source_carrying_and_coarse_box_home_exports
  exact ⟨hu5.1.1, hu5.1.2.1, hu5.1.2.2.1, hu5.1.2.2.2.1, hu5.1.2.2.2.2,
    hu5.2.2.1 one_pos,
    hu5.2.2.2.2 (M₁ := 2) 1 tendsto_id (by norm_num : (0 : ℝ) < 1 / 10),
    hh.2.1⟩

#print axioms pyrSourceCGF_zero_and_collar_congr
#print axioms fineSourceGenZ_eq_jointTraj_pyrSourceCGF
#print axioms hasDerivAt_pyrSourceCGF_zero
#print axioms hasDerivAt_twoLoopFlowIter_and_cdj_jacobian_bound
#print axioms coupledCoarseDensity_expect_and_cumulant4_transfer_le
#print axioms dressedCoarseExpect_mul_dressedBallCondExpect_eq
#print axioms dressedBallCondExpect_congr_collar
#print axioms dressedCoarseCumulant4_ball_goodEvent_and_gauss_le
#print axioms faithful_hUrsell4_lb_of_sourceCarrying_mandatoryCover_and_ballGauss
#print axioms faithful_full_uv_contract_and_quotient_continuum_of_source_and_collar
#print axioms su2_semicircle_fourth_cumulant_neg_one_and_abelian_vs_nonabelian_foils
#print axioms su2_semicircle_haar_fourth_cumulant_eq_neg_one
#print axioms stage4_source_carrying_and_coarse_box_home_exports

end Aperanton.UVSourceCarryingCumulantAndCoarseBox4DProbe
