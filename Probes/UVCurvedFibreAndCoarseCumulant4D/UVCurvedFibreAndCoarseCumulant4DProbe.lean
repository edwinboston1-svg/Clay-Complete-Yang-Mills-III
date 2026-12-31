/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedFibreAndCoarseCumulant4D
import Aperanton.PathHomotopyUniversalCover4D

/-!
# Positive Verification Probe `K1`–`K6` for `Aperanton.UVCurvedFibreAndCoarseCumulant4D`
-/

set_option autoImplicit false

namespace Aperanton.UVCurvedFibreAndCoarseCumulant4DProbe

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
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D

/-- `K1`: `SU2Group` trajectory Fubini equivalence (`iterTrajPartition_eq_iterStapledBoltzmann4D`,
    `iterTrajExpect_top_eq_iterCondExpect`) and exact two-pyramid Markov factorization
    (`iterCondExpect_disjoint_pyramids_prod_eq`) on `cube4 16` at centers `0` and `(6, 6, 6, 6)`
    (`torusInfDist 16 0 (fun _ ↦ 6) = 6 ≥ 1 + 1 + 3`). -/
theorem k1_su2_traj_fubini_and_disjoint_pyramids
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (r : ℕ)
    (F₀ F₁ : (Link4D (scaleBox4D r (cube4 16)) → SU2Group) → ℝ)
    (hF₀_cont : Continuous F₀) (hF₁_cont : Continuous F₁)
    (hF₀_loc : ∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 16)) → SU2Group,
      (∀ e : Link4D (scaleBox4D r (cube4 16)),
        torusInfDist 16 0 (coarseProjSite r e.1) ≤ 1 → U₁ e = U₂ e) → F₀ U₁ = F₀ U₂)
    (hF₁_loc : ∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 16)) → SU2Group,
      (∀ e : Link4D (scaleBox4D r (cube4 16)),
        torusInfDist 16 (fun _ ↦ 6) (coarseProjSite r e.1) ≤ 1 → U₁ e = U₂ e) →
        F₁ U₁ = F₁ U₂)
    (V : Link4D (cube4 16) → SU2Group) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    torusInfDist 16 0 (fun _ ↦ (6 : ZMod 16)) = 6 ∧
    iterTrajPartition SU2Group s aSeq β₀ (cube4 16) r V =
      iterStapledBoltzmann4D SU2Group s aSeq β₀ (cube4 16) r V ∧
    iterTrajExpect SU2Group s aSeq β₀ (cube4 16) r V (fun ω ↦ F₀ (trajTopConfig V ω)) =
      iterCondExpect SU2Group s aSeq β₀ (cube4 16) r F₀ V ∧
    iterCondExpect SU2Group s aSeq β₀ (cube4 16) r (fun U ↦ F₀ U * F₁ U) V =
      iterTrajExpect SU2Group s aSeq β₀ (cube4 16) r V
        (fun ω ↦ pyrCondExpect SU2Group s aSeq β₀ 16 r 1 0 F₀ V ω *
          pyrCondExpect SU2Group s aSeq β₀ 16 r 1 (fun _ ↦ 6) F₁ V ω) := by
  let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
  have hs := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  have hdist : torusInfDist 16 0 (fun _ ↦ (6 : ZMod 16)) = 6 := by decide
  let z1 : Site4D (cube4 16) := fun _ ↦ 6
  let z : Fin 2 → Site4D (cube4 16) := ![0, z1]
  have hsep : ∀ i j : Fin 2, i ≠ j → 1 + 1 + 3 ≤ torusInfDist 16 (z i) (z j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change 5 ≤ torusInfDist 16 0 z1; decide
    · change 5 ≤ torusInfDist 16 z1 0; decide
    · exact absurd rfl hij
  let F2 : Fin 2 → (Link4D (scaleBox4D r (cube4 16)) → SU2Group) → ℝ := ![F₀, F₁]
  have hcont2 : ∀ i : Fin 2, Continuous (F2 i) := fun i ↦ by fin_cases i <;> assumption
  have hloc2 : ∀ (i : Fin 2) (U₁ U₂ : Link4D (scaleBox4D r (cube4 16)) → SU2Group),
      (∀ e : Link4D (scaleBox4D r (cube4 16)),
        torusInfDist 16 (z i) (coarseProjSite r e.1) ≤ 1 → U₁ e = U₂ e) →
      F2 i U₁ = F2 i U₂ := fun i ↦ by fin_cases i <;> assumption
  have hfac := iterCondExpect_disjoint_pyramids_prod_eq SU2Group hs aSeq β₀ (M := 16)
    (r := r) (k := 2) z (fun _ ↦ 1) hsep F2 hcont2 hloc2 V
  simp only [Fin.prod_univ_two, z, F2, Matrix.cons_val_zero, Matrix.cons_val_one] at hfac
  exact ⟨hdist, iterTrajPartition_eq_iterStapledBoltzmann4D SU2Group hs aSeq β₀ (cube4 16) r V,
    iterTrajExpect_top_eq_iterCondExpect SU2Group hs aSeq β₀ (cube4 16) r hF₀_cont V, hfac⟩

/-- `K2`: Exact rational pins of `pyrTransferErrPoly` (`pyrTransferErrPoly 1 0 = 0`,
    `pyrTransferErrPoly 0 (1 / 2) = 45 / 8`, linear `≤ 102 * (B_loc + 1) ^ 3 * ε_pyr` envelope)
    and `SU2Group` instantiation of `pyrCondExpect_discharges_htail_hfib2_hfib4` (`UCFC2a`). -/
theorem k2_su2_pyrCondExpect_eliminates_hfib2_and_hfib4
    (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (σ : Fin 4 → Site4D (scaleBox4D r (cube4 M)))
    (hsep : ∀ i j : Fin 4, i ≠ j →
      2 * R + 3 ≤ torusInfDist M (coarseProjSite r (σ i)) (coarseProjSite r (σ j)))
    (F : Fin 4 → (Link4D (scaleBox4D r (cube4 M)) → SU2Group) → ℝ)
    (hF_cont : ∀ i : Fin 4, Continuous (F i))
    (hF_loc1 : ∀ (i : Fin 4) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → SU2Group),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        SiteNear4D (scaleBox4D r (cube4 M)) 1 (σ i) e.1 → U₁ e = U₂ e) → F i U₁ = F i U₂)
    (ψ : Fin 4 → (Link4D (cube4 M) → SU2Group) → ℝ)
    {B_loc ε_pyr : ℝ} (hB_nn : 0 ≤ B_loc) (hε_nn : 0 ≤ ε_pyr) (hε_le1 : ε_pyr ≤ 1)
    (V : Link4D (cube4 M) → SU2Group)
    (hψ_bdd : ∀ i : Fin 4, |ψ i V| ≤ B_loc)
    (hpyr : ∀ (i : Fin 4) (ω : TrajLink4D (cube4 M) r → SU2Group),
      |pyrCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq aSeq β₀
        M r R (coarseProjSite r (σ i)) (F i) V ω - ψ i V| ≤ ε_pyr) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    pyrTransferErrPoly 1 0 = 0 ∧
    pyrTransferErrPoly 0 (1 / 2) = 45 / 8 ∧
    pyrTransferErrPoly B_loc ε_pyr ≤ 102 * (B_loc + 1) ^ 3 * ε_pyr ∧
    (∀ i : Fin 4, |iterCondExpect SU2Group s aSeq β₀ (cube4 M) r (F i) V - ψ i V| ≤ ε_pyr) ∧
    (∀ i j : Fin 4, i ≠ j →
      |iterCondCov2 SU2Group s aSeq β₀ (cube4 M) r (F i) (F j) V| ≤ 4 * ε_pyr ^ 2) ∧
    |iterCondProdDefect4 SU2Group s aSeq β₀ (cube4 M) r F V| ≤
      8 * (B_loc + ε_pyr) ^ 3 * ε_pyr := by
  have hs := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  have hp0 : pyrTransferErrPoly 1 0 = 0 := by unfold pyrTransferErrPoly; norm_num
  have hphalf : pyrTransferErrPoly 0 (1 / 2) = 45 / 8 := by unfold pyrTransferErrPoly; norm_num
  have hlin := (pyrTransferErrPoly_zero_and_le_linear hB_nn hε_nn hε_le1).2
  have hd := pyrCondExpect_discharges_htail_hfib2_hfib4 SU2Group hs aSeq β₀ hR σ hsep F hF_cont
    hF_loc1 ψ hB_nn hε_nn V hψ_bdd hpyr
  exact ⟨hp0, hphalf, hlin, hd.1, hd.2.1, hd.2.2⟩

/-- `K3`: Concrete 4-vector rational/negative-coordinate KAT on `coarseProjSite_idxSite_cellIdx_eq`
    (`![5 / 4, -3 / 8, 0, 7 / 2]` at `r = 3`, `a = 1 / 16` projects to `![(2 : ZMod 8), -1, 0, 7]`)
    plus unconditional coarse separation of `uvPlanarSquareQuadruple4D` at `s₀ = 1`, `s₁ = 10`,
    `M₁ = 2`, `R = 1` (`UCFC2b`). -/
theorem k3_dyadic_coarseProjSite_and_planar_square_sep
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (K : ℕ → ℕ) {m : ℕ} (hsm : 10 ≤ m)
    {x : SpacetimeN 4}
    (hx : ∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ 1).f i (x i) ≠ 0) :
    have : NeZero (uvCoarseSide 2 K 10 m) :=
      ⟨(twoLoopTorusSide_pos (by decide : 0 < 2) (fun _ ↦ K m) 10).ne'⟩
    let p_pt : SpacetimeN 1 := fun _ ↦ ![5 / 4, -3 / 8, 0, 7 / 2]
    coarseProjSite 3 (idxSite (scaleBox4D 3 (cube4 8)) (cellIdx (1 / 16) 1 p_pt 0)) =
      ![(2 : ZMod 8), -1, 0, 7] ∧
    ∀ i j : Fin 4, i ≠ j →
      5 ≤ torusInfDist (uvCoarseSide 2 K 10 m)
        (coarseProjSite (m - 10)
          (idxSite (scaleBox4D (m - 10) (cube4 (uvCoarseSide 2 K 10 m)))
            (cellIdx (twoLoopSpacing ℓ_conf 2 m) 4 x i)))
        (coarseProjSite (m - 10)
          (idxSite (scaleBox4D (m - 10) (cube4 (uvCoarseSide 2 K 10 m)))
            (cellIdx (twoLoopSpacing ℓ_conf 2 m) 4 x j))) := by
  let p_pt : SpacetimeN 1 := fun _ ↦ ![5 / 4, -3 / 8, 0, 7 / 2]
  have hcell_eq : coarseProjSite 3 (idxSite (scaleBox4D 3 (cube4 8))
      (cellIdx (1 / 16) 1 p_pt 0)) = ![(2 : ZMod 8), -1, 0, 7] := by
    rw [coarseProjSite_idxSite_cellIdx_eq 3 (cube4 8) (by norm_num : (0 : ℝ) < 1 / 16) 1 p_pt 0]
    have hsp : (2 : ℝ) ^ 3 * (1 / 16 : ℝ) = 1 / 2 := by norm_num
    rw [hsp]
    funext μ
    unfold idxSite cellIdx
    have fl0 : ⌊(5 / 4 : ℝ) / (1 / 2 : ℝ)⌋ = 2 := by
      rw [Int.floor_eq_iff]; norm_num
    have fl1 : ⌊(-3 / 8 : ℝ) / (1 / 2 : ℝ)⌋ = -1 := by
      rw [Int.floor_eq_iff]; norm_num
    have fl2 : ⌊(0 : ℝ) / (1 / 2 : ℝ)⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    have fl3 : ⌊(7 / 2 : ℝ) / (1 / 2 : ℝ)⌋ = 7 := by
      rw [Int.floor_eq_iff]; norm_num
    fin_cases μ
    · dsimp [p_pt]; rw [fl0]; rfl
    · dsimp [p_pt]; rw [fl1]; rfl
    · dsimp [p_pt]; rw [fl2]; rfl
    · dsimp [p_pt]; rw [fl3]; rfl
  have hsep := (uvPlanarSquare_coarseProjSite_sep (M₁ := 2) hℓ K 1 10 1 (by decide) hsm hx).2
  exact ⟨hcell_eq, hsep⟩

/-- `K4`: Intrinsic `UnivCover su2IsCompactConnectedSimpleLieGroup` instantiation of
    `faithful_hUrsell4_lb_of_pyramid_and_coarse_octave` (`UCFC3a`) with zero auxiliary quotient
    group `(G, L)`. -/
theorem k4_univCover_intrinsic_hUrsell4_lb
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
    (M_loc ε_pyr : ℕ → ℝ)
    (hdesc_pyr : ∀ᶠ m : ℕ in atTop,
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
      let B_loc := (65 / 64 : ℝ) * M_loc m
      0 ≤ M_loc m ∧ 0 ≤ ε_pyr m ∧
      g_floor ≤ |g_eff m| ∧
      pyrTransferErrPoly B_loc (ε_pyr m) ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
        (∀ (i : Fin 4) (V : Link4D Nc → UnivCover su2IsCompactConnectedSimpleLieGroup),
          |Φ m x i V| ≤ M_loc m) ∧
        (∀ (i : Fin 4) (V : Link4D Nc → UnivCover su2IsCompactConnectedSimpleLieGroup)
          (ω : TrajLink4D Nc r → UnivCover su2IsCompactConnectedSimpleLieGroup),
          |pyrCondExpect (UnivCover su2IsCompactConnectedSimpleLieGroup) F_sc.wilsonPlaq
              (aSeq m) β_m M_c r R (coarseProjSite r (σ_x i))
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_m (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) V ω -
            ζ * Φ m x i V| ≤ ε_pyr m) ∧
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
  faithful_hUrsell4_lb_of_pyramid_and_coarse_octave
    (univCoverIsCompactConnectedSimpleLieGroup su2IsCompactConnectedSimpleLieGroup) F_sc
    hℓ hβ_sc₁ hδ_sc₁_lo K s₀ hs₁_pos hR hscale hC_Z hs₁_large ε_jac aSeq hε_jac
    hg_floor g_eff Φ hΦ_cont M_loc ε_pyr hdesc_pyr

/-- `K5`: `SU2Group` instantiation of `pyrCollarOsc_and_goodEvent_deviation_le` (`UCFC4a`) on
    `plaqCubeCellField` AND unconditional separation tightness control
    (`iterCondCov2_coinciding_center_pos_foil`, `UCFC4b`) proving
    `∃ F, Continuous F ∧ 0 < iterCondCov2 SU2Group ... F F V` when `torusInfDist = 0`. -/
theorem k5_su2_pyrCollarOsc_and_coinciding_center_foil
    (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R : ℕ} [NeZero M] (hr : 1 ≤ r) (hR : 1 ≤ R)
    (σ : Site4D (scaleBox4D r (cube4 M))) (V : Link4D (cube4 M) → SU2Group)
    (ω : TrajLink4D (cube4 M) r → SU2Group) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let z := coarseProjSite r σ
    let Fp := plaqCubeCellField s σ
    0 ≤ pyrCollarOsc SU2Group s aSeq β₀ M r R z Fp V ∧
    |pyrCondExpect SU2Group s aSeq β₀ M r R z Fp V ω -
        iterCondExpect SU2Group s aSeq β₀ (cube4 M) r Fp V| ≤
      pyrCollarOsc SU2Group s aSeq β₀ M r R z Fp V ∧
    torusInfDist M z z = 0 ∧
    ∃ F : (Link4D (scaleBox4D r (cube4 M)) → SU2Group) → ℝ,
      Continuous F ∧ 0 < iterCondCov2 SU2Group s aSeq β₀ (cube4 M) r F F V := by
  let L := su2IsCompactConnectedSimpleLieGroup
  let s := L.carrier.wilsonPlaq
  let z := coarseProjSite r σ
  let Fp := plaqCubeCellField s σ
  have hs := L.carrier.continuous_wilsonPlaq
  have hFp_loc : ∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → SU2Group,
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M z (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → Fp U₁ = Fp U₂ := by
    intro U₁ U₂ hU
    refine plaqCubeCellField_local s σ U₁ U₂ fun e he ↦ hU e ?_
    have hd1 : siteInfDist σ e.1 ≤ 1 := siteNear4D_imp_siteInfDist_le he
    have hd2 : torusInfDist M z (coarseProjSite r e.1) ≤ 1 := by
      rw [← siteInfDist_cube4]
      exact (siteInfDist_coarseProjSite_le r σ e.1).trans hd1
    omega
  have hosc := pyrCollarOsc_and_goodEvent_deviation_le SU2Group hs aSeq β₀ z
    (R := R) (continuous_plaqCubeCellField hs σ) hFp_loc V ω
  have hex_g : ∃ g : SU2Group, L.carrier.rep.ρ g ≠ 1 := by
    by_contra hall
    refine ker_carrierHom_ne_top L ?_
    ext g
    simp only [Subgroup.mem_top, iff_true, MonoidHom.mem_ker]
    exact Subtype.ext (not_not.mp fun hne ↦ hall ⟨g, hne⟩)
  obtain ⟨g, hg⟩ := hex_g
  have hex_ij : ∃ i j : Fin L.repDim,
      L.carrier.rep.ρ g i j ≠ (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) i j := by
    by_contra hall
    exact hg (Matrix.ext fun i j ↦ not_not.mp fun hne ↦ hall ⟨i, j, hne⟩)
  obtain ⟨i₀, j₀, hij_ne⟩ := hex_ij
  let e₀ : Link4D (scaleBox4D r (cube4 M)) := (0, 0)
  let F : (Link4D (scaleBox4D r (cube4 M)) → SU2Group) → ℝ :=
    fun U ↦ ‖L.carrier.rep.ρ (U e₀) i₀ j₀ -
      (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) i₀ j₀‖
  have hF_cont : Continuous F :=
    (((L.carrier.rep.ρ_cont i₀ j₀).comp (continuous_apply e₀)).sub continuous_const).norm
  have hF_ne : F (fun _ ↦ g) ≠ F (fun _ ↦ 1) := by
    dsimp only [F]
    rw [L.carrier.rep.ρ_one, sub_self, norm_zero]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij_ne)
  have hfoil := iterCondCov2_coinciding_center_pos_foil SU2Group hs aSeq β₀ hr z hF_cont
    (U₁ := fun _ ↦ g) (U₂ := fun _ ↦ 1) hF_ne V
  exact ⟨hosc.1, hosc.2.2.1, hfoil.1, F, hF_cont, hfoil.2⟩

/-- `K6`: `rfl` identity of exported constants with their home definitions (`UD1`–`UD2`). -/
theorem k6_home_exports_rfl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β ℓ_conf c_R r_af : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat δβ : ℕ → ℝ)
    (M₀ s₀ s₁ m N_g : ℕ) (K : ℕ → ℕ) :
    UVCurvedFibreAndCoarseCumulant4D.faithfulRescaledCubeField F Z β N =
      FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N ∧
    UVCurvedFibreAndCoarseCumulant4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m =
      FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m ∧
    UVCurvedFibreAndCoarseCumulant4D.killingCouplingRatio F L =
      UVOctaveScales4D.killingCouplingRatio F L ∧
    UVCurvedFibreAndCoarseCumulant4D.uvOctaveScale ℓ_conf s₀ =
      UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ ∧
    UVCurvedFibreAndCoarseCumulant4D.uvCoarseSide M₀ K s₁ m =
      UVOctaveScales4D.uvCoarseSide M₀ K s₁ m ∧
    UVCurvedFibreAndCoarseCumulant4D.faithfulOneLoopSlope F =
      GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ∧
    UVCurvedFibreAndCoarseCumulant4D.faithfulTwoLoopBetaSchedule F β δβ m =
      GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β δβ m ∧
    UVCurvedFibreAndCoarseCumulant4D.cAFCube d c_R N_g =
      UVShortDistanceAFAndAnnulus4D.cAFCube d c_R N_g ∧
    UVCurvedFibreAndCoarseCumulant4D.twoPointRadialAF c_R r_af =
      UVShortDistanceAFAndAnnulus4D.twoPointRadialAF c_R r_af :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aperanton.UVCurvedFibreAndCoarseCumulant4DProbe
