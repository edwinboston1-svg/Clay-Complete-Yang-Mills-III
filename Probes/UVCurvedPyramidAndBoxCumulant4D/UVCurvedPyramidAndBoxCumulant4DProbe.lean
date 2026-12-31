/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedPyramidAndBoxCumulant4D
import Aperanton.PathHomotopyUniversalCover4D

/-!
# Positive Verification Probe `K1`–`K6` for `Aperanton.UVCurvedPyramidAndBoxCumulant4D`
-/

set_option autoImplicit false

namespace Aperanton.UVCurvedPyramidAndBoxCumulant4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecCellReflection4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.PathHomotopyUniversalCover4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D

/-- `K1`: `SU2Group` instantiation of exact zero-error single-pyramid cumulant representation
    (`connSiteCumulant4_eq_jointTrajCumulant4_pyrCondExpect`, `UCPB1b`) and sharp `L^4` / `L^8`
    good-event cumulant transfer (`jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le`). -/
theorem k1_su2_jointTraj_pyrCondExpect_cumulant_and_L4_L8
    (aSeq : ℕ → ℝ) (β₀ Z : ℝ) {M r R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (σ : Fin 4 → Site4D (scaleBox4D r (cube4 M)))
    (hsep : ∀ i j : Fin 4, i ≠ j →
      2 * R + 3 ≤ torusInfDist M (coarseProjSite r (σ i)) (coarseProjSite r (σ j)))
    (ψ : Fin 4 → JointTrajCfg SU2Group (cube4 M) r → ℝ)
    (hψ_cont : ∀ i : Fin 4, Continuous (ψ i))
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hg4 : ∀ i : Fin 4,
      let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      let F_i := fun U ↦ Z * centred s β₀ (scaleBox4D r (cube4 M)) (plaqCubeCellField s) (σ i) U
      jointTrajExpect SU2Group s aSeq β₀ (cube4 M) r
        (fun p ↦ (pyrCondExpect SU2Group s aSeq β₀ M r R
          (coarseProjSite r (σ i)) F_i p.1 p.2) ^ 4) ≤ B ^ 4)
    (hψ4 : ∀ i : Fin 4,
      jointTrajExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        aSeq β₀ (cube4 M) r (fun p ↦ (ψ i p) ^ 4) ≤ B ^ 4)
    (hd4 : ∀ i : Fin 4,
      let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      let F_i := fun U ↦ Z * centred s β₀ (scaleBox4D r (cube4 M)) (plaqCubeCellField s) (σ i) U
      jointTrajExpect SU2Group s aSeq β₀ (cube4 M) r
        (fun p ↦ (pyrCondExpect SU2Group s aSeq β₀ M r R
          (coarseProjSite r (σ i)) F_i p.1 p.2 - ψ i p) ^ 4) ≤ ε ^ 4) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let g : Fin 4 → JointTrajCfg SU2Group (cube4 M) r → ℝ :=
      fun i p ↦ pyrCondExpect SU2Group s aSeq β₀ M r R (coarseProjSite r (σ i))
        (fun U ↦ Z * centred s β₀ (scaleBox4D r (cube4 M)) (plaqCubeCellField s) (σ i) U)
        p.1 p.2
    Z ^ 4 * connSiteCumulant4 SU2Group s β₀ (scaleBox4D r (cube4 M)) (plaqCubeCellField s) σ =
      jointTrajCumulant4 SU2Group s aSeq β₀ (cube4 M) r g ∧
    |Z ^ 4 * connSiteCumulant4 SU2Group s β₀ (scaleBox4D r (cube4 M)) (plaqCubeCellField s) σ -
        jointTrajCumulant4 SU2Group s aSeq β₀ (cube4 M) r ψ| ≤
      16 * B ^ 3 * ε := by
  let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
  have hs := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  have hrep := connSiteCumulant4_eq_jointTrajCumulant4_pyrCondExpect SU2Group hs aSeq β₀ Z hR
    (fun y ↦ continuous_plaqCubeCellField hs y)
    (fun y U₁ U₂ hU ↦ plaqCubeCellField_local s y U₁ U₂ hU) σ hsep
  let g : Fin 4 → JointTrajCfg SU2Group (cube4 M) r → ℝ :=
    fun i p ↦ pyrCondExpect SU2Group s aSeq β₀ M r R (coarseProjSite r (σ i))
      (fun U ↦ Z * centred s β₀ (scaleBox4D r (cube4 M)) (plaqCubeCellField s) (σ i) U)
      p.1 p.2
  have hg_cont : ∀ i : Fin 4, Continuous (g i) := fun i ↦
    continuous_joint_pyrCondExpect SU2Group hs aSeq β₀ M r R (coarseProjSite r (σ i))
      (continuous_const.mul ((continuous_plaqCubeCellField hs (σ i)).sub continuous_const))
  have htr := (jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le SU2Group hs aSeq β₀
    (cube4 M) r hg_cont hψ_cont).1 hB hε hg4 hψ4 hd4
  refine ⟨hrep.1, ?_⟩
  rw [hrep.1]
  exact htr

/-- `K2`: `SU2Group` instantiation of exact boundary-collar Duhamel FTC identity
    (`pyrCondExpect_sub_eq_intervalIntegral_collarCov`, `UCPB4a`). -/
theorem k2_su2_pyrCondExpect_duhamel_collarCov_ftc
    (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R : ℕ} [NeZero M] (hr : 1 ≤ r) (hR : 1 ≤ R)
    (σ : Site4D (scaleBox4D r (cube4 M)))
    (V : Link4D (cube4 M) → SU2Group) (ω₀ ω₁ : TrajLink4D (cube4 M) r → SU2Group) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let z := coarseProjSite r σ
    let F := plaqCubeCellField s σ
    pyrCondExpect SU2Group s aSeq β₀ M r R z F V ω₁ -
        pyrCondExpect SU2Group s aSeq β₀ M r R z F V ω₀ =
      ∫ t in (0 : ℝ)..1, pyrDuhamelCollarCov SU2Group s aSeq β₀ M r R z F V ω₀ ω₁ t := by
  let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
  have hs := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  have hloc : ∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → SU2Group,
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M (coarseProjSite r σ) (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) →
      plaqCubeCellField s σ U₁ = plaqCubeCellField s σ U₂ := by
    intro U₁ U₂ hU
    refine plaqCubeCellField_local s σ U₁ U₂ fun e he ↦ hU e ?_
    have hd1 : siteInfDist σ e.1 ≤ 1 := siteNear4D_imp_siteInfDist_le he
    have hd2 : torusInfDist M (coarseProjSite r σ) (coarseProjSite r e.1) ≤ 1 := by
      rw [← siteInfDist_cube4]
      exact (siteInfDist_coarseProjSite_le r σ e.1).trans hd1
    omega
  exact pyrCondExpect_sub_eq_intervalIntegral_collarCov SU2Group hs aSeq β₀ hr
    (coarseProjSite r σ) (continuous_plaqCubeCellField hs σ) hloc V ω₀ ω₁

/-- `K3`: Worked-out `N_g = 2`, `I = Fin 2`, `J = Fin 2` (`4 × 4` block-diagonal identity matrix)
    KAT on `multidim_gauss_color_multiChan_quad_four_conn_eq` (`UCPB2a`): each `2 × 2` 4-cycle
    trace equals `2`, summing to `6`, so the connected 4-point cumulant is `16 * 2 * 6 = 192`. -/
theorem k3_two_color_two_channel_gauss_kat :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ℓ : Fin 4 → Fin 2 → Fin 2 → ℝ := fun _ α i ↦ if α = i then 1 else 0
    let Q_blk := blockDiagColorMat 2 Q
    let Φ := fun (r : Fin 4) (v : (Fin 2 × Fin 2) → ℝ) ↦ gaussColorMultiChanQuad Q 2 (ℓ r) v
    gaussFullCumulant4 Q_blk Φ = 192 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ℓ : Fin 4 → Fin 2 → Fin 2 → ℝ := fun _ α i ↦ if α = i then 1 else 0
  have hQ : Q.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hcoerc : ∀ v : Fin 2 → ℝ, (1 : ℝ) * (∑ i : Fin 2, (v i) ^ 2) ≤ quadFormMat Q v := by
    intro v
    unfold quadFormMat
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [Q, Matrix.one_apply, ↓reduceIte, h01, h10]
    linarith
  have hu := multidim_gauss_color_multiChan_quad_four_conn_eq 2 Q hQ one_pos hcoerc ℓ
  have hQinv : Q⁻¹ = 1 := by
    have hu1 : IsUnit Q.det := by simp [Q]
    calc Q⁻¹ = Q⁻¹ * Q := by dsimp [Q]; rw [Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul Q hu1
  have hM : ∀ r s : Fin 4, interChanCovMat Q ℓ r s = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro r s
    ext α β
    unfold interChanCovMat
    rw [hQinv]
    fin_cases α <;> fin_cases β <;>
      simp [ℓ, Matrix.one_mulVec, dotProduct]
  dsimp only at hu ⊢
  rw [hu, hM 0 1, hM 1 2, hM 2 3, hM 3 0, hM 1 3, hM 3 2, hM 2 0, hM 0 2, hM 2 1]
  simp only [Matrix.mul_one, Matrix.trace, Matrix.diag, Matrix.one_apply, ↓reduceIte,
    Fin.sum_univ_two]
  norm_num

/-- `K4`: `SU(2)` fundamental (`d = 2, c_R = 4, N_g = 3`) 1-loop and Caswell–Jones 2-loop
    instantiation of `freeOrderedCurvSqFourPoint_eq_ymFreeUrsell4_div_sixteen` and
    `cAFCubeUrsell4Const_1loop_and_2loop_derivation` (`UCPB2b`). -/
theorem k4_su2_cAFCubeUrsell4Const_1loop_2loop_and_tetra_zero
    {Λ : ℝ} (hΛ : 0 < Λ) :
    cAFCubeUrsell4Const 2 4 3 = 81 / 239878144 ∧
    (∀ r : ℝ, 0 < r →
      freeOrderedCurvSqFourPoint 3 (squareConfig4D r) = 324 / (Real.pi ^ 8 * r ^ 16) ∧
      freeOrderedCurvSqFourPoint 3 (tetraConfig4D r) = 0) ∧
    Tendsto (fun r : ℝ ↦
      r ^ 16 * (Real.log (1 / r)) ^ 4 * cubeFieldFreeUrsell4_1Loop 2 4 3 Λ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (81 / 239878144)) ∧
    Tendsto (fun r : ℝ ↦
      r ^ 16 * (Real.log (1 / r)) ^ 4 * cubeFieldFreeUrsell4_2Loop 2 4 3 Λ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (81 / 239878144)) ∧
    (∀ r : ℝ, 0 < r → 1 < Real.log (1 / (Λ * r)) →
      cubeFieldFreeUrsell4_2Loop 2 4 3 Λ r /
          (cubeFieldFreeWick2Loop 2 4 3 Λ ![r, 0, 0, 0]) ^ 2 = 1 / 4) := by
  have hc4 : cAFCubeUrsell4Const 2 4 3 = 81 / 239878144 := by
    unfold cAFCubeUrsell4Const; norm_num
  have hs3 : shortDistanceSquareVertexRatio 3 = 1 / 4 := by
    unfold shortDistanceSquareVertexRatio; norm_num
  have hder := cAFCubeUrsell4Const_1loop_and_2loop_derivation
    (d := 2) (N_g := 3) le_rfl (by decide) (by norm_num : (0 : ℝ) < 4) hΛ
  have h1 := hder.2.2.2.1
  have h2 := hder.2.2.2.2.1
  rw [hc4] at h1 h2
  refine ⟨hc4, fun r hr ↦ ?_, h1, h2, fun r hr hL1 ↦ ?_⟩
  · have hf := (freeOrderedCurvSqFourPoint_eq_ymFreeUrsell4_div_sixteen 3).2.2 r hr
    refine ⟨?_, hf.2⟩
    rw [hf.1]
    norm_num
  · rw [(hder.2.2.2.2.2 r hr hL1).2, hs3]

/-- `K5`: `UnivCover su2IsCompactConnectedSimpleLieGroup` instantiation of the `16^m`-free
    `L^8` small-field event weld `faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box`. -/
theorem k5_univCover_su2_L8_goodEvent_hUrsell4_lb
    {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier (UnivCover su2IsCompactConnectedSimpleLieGroup) d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (K : ℕ → ℕ)
    (s₀ : ℕ) {s₁ R : ℕ} (hs₁_pos : 1 ≤ s₁) (hR : 1 ≤ R)
    (hscale : 80 * (2 * R + 3) * 2 ^ s₀ ≤ 2 ^ s₁ * M₁)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    (hs₁_large : 1024 * C_Z ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ))
    (ε_jac aSeq : ℕ → ℕ → ℝ)
    (hε_jac : ∀ m j : ℕ, j < m - s₁ →
      |ε_jac m j| ≤ C_Z / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (Φ : ∀ m : ℕ, SpacetimeN 4 → Fin 4 →
      (Link4D (cube4 (uvCoarseSide M₁ K s₁ m)) →
        UnivCover su2IsCompactConnectedSimpleLieGroup) → ℝ)
    (hΦ_cont : ∀ (m : ℕ) (x : SpacetimeN 4) (i : Fin 4), Continuous (Φ m x i))
    (M_8 ε_good p_bad : ℕ → ℝ)
    (G_good : ∀ m : ℕ, SpacetimeN 4 →
      Set (JointTrajCfg (UnivCover su2IsCompactConnectedSimpleLieGroup)
        (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁)))
    (hdesc_L8 : ∀ᶠ m : ℕ in atTop,
      have : NeZero (uvCoarseSide M₁ K s₁ m) :=
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) (fun _ ↦ K m) s₁).ne'⟩
      let M_c := uvCoarseSide M₁ K s₁ m
      let Nc := cube4 M_c
      let r := m - s₁
      let β_m := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
      let L_sc := univCoverIsCompactConnectedSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
      let r₀ := uvOctaveScale ℓ_conf s₀ / 20
      let ε_tot := (ε_good m ^ 4 + 16 * M_8 m ^ 4 * Real.sqrt (p_bad m)) ^ ((1 / 4 : ℝ))
      0 ≤ M_8 m ∧ 0 ≤ ε_good m ∧ 0 ≤ p_bad m ∧
      g_floor ≤ |g_eff m| ∧
      16 * M_8 m ^ 3 * ε_tot ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
        let g_pyr : Fin 4 →
            JointTrajCfg (UnivCover su2IsCompactConnectedSimpleLieGroup) Nc r → ℝ :=
          fun i p ↦ pyrCondExpect (UnivCover su2IsCompactConnectedSimpleLieGroup)
            F_sc.wilsonPlaq (aSeq m) β_m M_c r R (coarseProjSite r (σ_x i))
            (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_m (scaleBox4D r Nc)
              (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) p.1 p.2
        MeasurableSet (G_good m x) ∧
        jointTrajExpect (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
            (aSeq m) β_m Nc r ((G_good m x)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad m ∧
        (∀ i : Fin 4,
          jointTrajExpect (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
            (aSeq m) β_m Nc r (fun p ↦ (g_pyr i p) ^ 8) ≤ M_8 m ^ 8) ∧
        (∀ i : Fin 4,
          jointTrajExpect (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
            (aSeq m) β_m Nc r (fun p ↦ (ζ * Φ m x i p.1) ^ 8) ≤ M_8 m ^ 8) ∧
        (∀ (i : Fin 4)
          (p : JointTrajCfg (UnivCover su2IsCompactConnectedSimpleLieGroup) Nc r),
          p ∈ G_good m x → |g_pyr i p - ζ * Φ m x i p.1| ≤ ε_good m) ∧
        |iterCoarseCumulant4 (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
            (aSeq m) β_m Nc r (Φ m x) -
            ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 16 : ℝ) *
            (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4)) :
    let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
    ∃ δ4_F : ℝ, 0 < δ4_F ∧
      ∀ᶠ m : ℕ in atTop,
        δ4_F ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ :=
  faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box
    (univCoverIsCompactConnectedSimpleLieGroup su2IsCompactConnectedSimpleLieGroup) F_sc
    hℓ hβ_sc₁ hδ_sc₁_lo K s₀ hs₁_pos hR hscale hC_Z hs₁_large ε_jac aSeq hε_jac
    hg_floor g_eff Φ hΦ_cont M_8 ε_good p_bad G_good hdesc_L8

/-- `K6`: `SU2Group` BCH rescaled curvature bound (`UCPB3b`), `UCPB5` benchmarks/foils, and
    `stage3_curved_pyramid_and_box_cumulant_home_exports`. -/
theorem k6_su2_bch_curv_foils_and_home_exports
    {a : ℝ} (ha : 0 < a) (x : Site4D (cube4 4)) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let hX0 : ∀ _e : Link4D (cube4 4),
        (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ∈
          lieTangent (carrierRange L) (isClosed_carrierRange L) :=
      fun _ ↦ (lieTangent (carrierRange L) (isClosed_carrierRange L)).zero_mem
    let Z_a := canonicalCubeScale (killingRatio L) (fun _ : ℕ ↦ a) 0
    |Z_a * (1 - plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L a (fun _ ↦ 0) hX0))| ≤
      (100 / ((L.repDim : ℝ) * killingRatio L)) * a ∧
    cAFCube 2 4 3 = 9 / 7744 ∧
    shortDistanceSquareVertexRatio 8 < shortDistanceSquareVertexRatio 3 ∧
    (4 : ℝ) < 44 / Real.pi ^ 2 ∧
    Tendsto (fun m : ℕ ↦ ((16 : ℝ) ^ (5 * m))⁻¹ * ((16 : ℝ) ^ m) ^ 4) atTop (𝓝 0) ∧
    cAFCubeUrsell4Const 2 4 3 = 1728 * (3 : ℝ) / (14641 * (2 : ℝ) ^ 4 * (4 : ℝ) ^ 8) := by
  let L := su2IsCompactConnectedSimpleLieGroup
  let hX0 : ∀ _e : Link4D (cube4 4),
      (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ∈
        lieTangent (carrierRange L) (isClosed_carrierRange L) :=
    fun _ ↦ (lieTangent (carrierRange L) (isClosed_carrierRange L)).zero_mem
  have hbch := (plaqCubeCellField_rescaled_bch_curv_quad_approx_le L ha hX0
    (M₀ := 0) (M₁ := 0) le_rfl le_rfl
    (fun _ ↦ by rw [frobNorm_zero]) x
    (fun f ↦ by
      have h0 : linCurv4D (fun _ : Link4D (cube4 4) ↦ (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
          (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2 = 0 := by
        unfold linCurv4D; simp
      rw [h0, frobNorm_zero, mul_zero])
    (by rw [mul_zero]; exact zero_le_one)).1
  have hlat0 : ∀ f : CubeFace4D,
      frobNorm (latCurv4D a
        (fun _ : Link4D (cube4 4) ↦ (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
        (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2 = 0 := by
    intro f
    have h0 : latCurv4D a
        (fun _ : Link4D (cube4 4) ↦ (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
        (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2 = 0 := by
      unfold latCurv4D linCurv4D bchCurvComm4D lieBrack
      simp
    rw [h0, frobNorm_zero]; norm_num
  have hQ0 : (1 / (48 * (L.repDim : ℝ) * killingRatio L * a ^ 2)) *
      ∑ f : CubeFace4D,
        frobNorm (latCurv4D a
          (fun _ : Link4D (cube4 4) ↦ (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
          (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2 = 0 := by
    simp [hlat0]
  have hrhs : (100 / ((L.repDim : ℝ) * killingRatio L)) * ((0 : ℝ) + 0 + 1) ^ 6 * a =
      (100 / ((L.repDim : ℝ) * killingRatio L)) * a := by ring
  rw [hQ0, sub_zero, hrhs] at hbch
  have hf := color_scaling_and_rare_spike_L4_vs_Linf_foils
  exact ⟨hbch, hf.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2,
    stage3_curved_pyramid_and_box_cumulant_home_exports.1⟩

end Aperanton.UVCurvedPyramidAndBoxCumulant4DProbe
