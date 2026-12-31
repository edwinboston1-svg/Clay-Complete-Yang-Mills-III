/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

/-!
# Positive Probe & Compiled Countermodels for
# `Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D`
-/

set_option autoImplicit false

namespace Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.LatticeGroup4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open SignedPerm4

/-- **`P1`:** Concrete `SUNGroup 2` moving-octave two-loop verification (`MOAF1a`–`MOAF1c`) AND
    compiled countermodel refuting `Forged1` at `r = 2 > movingOctaveRadiusCap 1 1 = 1 / 2`. -/
theorem probe_moaf1_su2_moving_octave_and_countermodel :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let s₁ := movingOctaveSel 1 2 3 (1 / 16)
    4 ≤ s₁ ∧
    twoLoopSpacing 1 2 s₁ ≤ (1 / 16 : ℝ) / (2 : ℝ) ^ 3 ∧
    (1 / 16 : ℝ) / (2 : ℝ) ^ 3 < 2 * twoLoopSpacing 1 2 s₁ ∧
    0 < faithfulTwoLoopBetaSchedule F₂ (2 * faithfulOneLoopSlope F₂) (fun _ ↦ 0) s₁ ∧
    Tendsto
      (fun r : ℝ ↦
        (faithfulOneLoopSlope F₂ * Real.log (1 / r) /
          faithfulTwoLoopBetaSchedule F₂ (2 * faithfulOneLoopSlope F₂) (fun _ ↦ 0)
            (movingOctaveSel 1 2 3 r)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) ∧
    (0 < (2 : ℝ) ∧ movingOctaveSel 1 1 0 2 < 0 + 1) := by
  let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
  have hcap : (1 / 16 : ℝ) ≤ movingOctaveRadiusCap 1 2 := by
    unfold movingOctaveRadiusCap
    exact le_min (by norm_num) (by norm_num)
  have hw := movingOctaveSel_spacing_and_log_window one_pos (by decide : 0 < 2) 3
    (by norm_num : (0 : ℝ) < 1 / 16) hcap
  have h2l := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F₂ one_pos (by decide : 0 < 2) 3
    (β_cross := 2 * faithfulOneLoopSlope F₂)
    (δβ := fun _ ↦ 0) (B_δ := 0)
    le_rfl le_rfl
    (fun _ ↦ by
      have hc : 0 < faithfulOneLoopSlope F₂ := by
        unfold faithfulOneLoopSlope; have h := F₂.hc_R_pos; positivity
      linarith)
    (fun _ ↦ by norm_num)
  have hcm1 : movingOctaveSel 1 1 0 2 = 0 := by
    unfold movingOctaveSel
    have hle0 : Real.log ((1 : ℝ) / ((1 : ℕ) * (2 : ℝ))) / Real.log 2 ≤ 0 := by
      have hlg_neg : Real.log ((1 : ℝ) / ((1 : ℕ) * (2 : ℝ))) ≤ 0 :=
        Real.log_nonpos (by norm_num) (by norm_num)
      exact div_nonpos_of_nonpos_of_nonneg hlg_neg (Real.log_nonneg (by norm_num))
    rw [Nat.ceil_eq_zero.mpr hle0]
  exact ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1,
    h2l.2.2.1 (movingOctaveSel 1 2 3 (1 / 16)), h2l.2.2.2.2.2,
    by norm_num, by rw [hcm1]; decide⟩

/-- **`P2`:** Concrete `squareConfig4D (1 / 4)` tree-vertex pinch (`MOAF2a`–`MOAF2b`) AND compiled
    coincident-point countermodel (`a = 1 / 200`, `x = 0`) refuting `Forged2`. -/
theorem probe_moaf2_tree_vertex_pinch_and_coincident_countermodel :
    let r : ℝ := 1 / 4
    let a : ℝ := 1 / 16
    let g : ℝ := 1 / 2
    let S := latHalfBox4 a r
    (1 / 1048576 : ℝ) * (g ^ 2 / r ^ 4) ≤
      g ^ 2 * treeVertexBallInt4D a 1 (squareConfig4D r) ∧
    g ^ 2 * treeVertexBallInt4D a 1 (squareConfig4D r) ≤
      1200000 * (g ^ 2 / r ^ 4) ∧
    (1 / 1048576 : ℝ) * (g ^ 2 / r ^ 4) ≤
      g ^ 2 * treeVertexLatSum4D a S (squareConfig4D r) ∧
    g ^ 2 * treeVertexLatSum4D a S (squareConfig4D r) ≤
      307200000 * (g ^ 2 / r ^ 4) ∧
    1200000 / (1 : ℝ) ^ 4 <
      treeVertexBallInt4D (1 / 200) 1 (fun _ : Fin 4 ↦ (0 : Spacetime4)) := by
  have hp := treeVertexBallInt4D_and_latSum4D_lower_and_squareConfig4D_pinch
    (r := 1 / 4) (a := 1 / 16) (R := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    Finset.Subset.rfl (1 / 2)
  obtain ⟨_, hdiv_fn, _⟩ := treeVertexBallInt4D_zero_diverges_as_inv_a_pow4 one_pos
  have hdiv := hdiv_fn (by norm_num : (0 : ℝ) < 1 / 200) (by norm_num)
  refine ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, ?_⟩
  have hgt : 1200000 / (1 : ℝ) ^ 4 < (1 / 256 : ℝ) / (1 / 200 : ℝ) ^ 4 := by norm_num
  exact lt_of_lt_of_le hgt hdiv

/-- **`P3`:** Concrete `ymExpect4D (SUNGroup 2)` verification of `MOAF3a`–`MOAF3c` on `cube4 6`
    (`n = 3`) AND compiled `SUNGroup 2` countermodels (`= 1 ≠ 0` and `= -2 < 0`) refuting
    `Forged3` and `Forged4`. -/
theorem probe_moaf3_su2_cumulant_symmetries_rp_and_countermodels :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let y₁ : Site4D (cube4 6) := 0
    let y₂ : Site4D (cube4 6) := ![1, 2, 0, 0]
    let z₁ : Site4D (cube4 6) := ![4, 0, 0, 0]
    let z₂ : Site4D (cube4 6) := ![4, 2, 0, 0]
    let σ_pn : Fin 4 → Site4D (cube4 6) := ![y₁, y₂, z₁, z₂]
    let φc := centred F₂.wilsonPlaq (17 / 3) (cube4 6) (plaqCubeCellField F₂.wilsonPlaq)
    connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq (17 / 3) (cube4 6)
        (faithfulRescaledCubeField F₂ 3 (17 / 3) (cube4 6))
        (fun i ↦ actCellIso (reflAxis 1) (σ_pn (Equiv.swap 0 2 i)) + y₂) =
      81 * connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq (17 / 3) (cube4 6)
        (plaqCubeCellField F₂.wilsonPlaq) σ_pn ∧
    connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 6)
        (plaqCubeCellField F₂.wilsonPlaq) σ_pn = 0 ∧
    -2 * ymExpect4D (SUNGroup 2) F₂.wilsonPlaq (17 / 3) (cube4 6)
          (fun U ↦ φc (cellRefl0 y₁) U * φc y₁ U) *
        ymExpect4D (SUNGroup 2) F₂.wilsonPlaq (17 / 3) (cube4 6)
          (fun U ↦ φc (cellRefl0 y₂) U * φc y₂ U) ≤
      connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq (17 / 3) (cube4 6)
        (plaqCubeCellField F₂.wilsonPlaq) ![cellRefl0 y₁, cellRefl0 y₂, y₁, y₂] ∧
    (∃ Y : Fin 4 → (Link4D (cube4 6) → SUNGroup 2) → ℝ,
      ymConnCumulant4 (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 6) Y = 1) ∧
    (∃ F_bad : (Link4D (cube4 4) → SUNGroup 2) → ℝ,
      ymExpect4D (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 4) F_bad = 0 ∧
      ymExpect4D (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 4)
        (fun U ↦ F_bad (reflLinkConfig0 U) * F_bad U) = -2) := by
  let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
  let y₁ : Site4D (cube4 6) := 0
  let y₂ : Site4D (cube4 6) := ![1, 2, 0, 0]
  let z₁ : Site4D (cube4 6) := ![4, 0, 0, 0]
  let z₂ : Site4D (cube4 6) := ![4, 2, 0, 0]
  let σ_pn : Fin 4 → Site4D (cube4 6) := ![y₁, y₂, z₁, z₂]
  have hsym_sc := (su2_connSiteCumulant4_signedPerm4_shift_perm_and_scale
    (17 / 3) 3 6 (reflAxis 1) y₂ (Equiv.swap 0 2)
    (fun i ↦ actCellIso (reflAxis 1) (σ_pn (Equiv.swap 0 2 i)) + y₂)).2.2.2
  have hsym_sh := (su2_connSiteCumulant4_signedPerm4_shift_perm_and_scale
    (17 / 3) 3 6 (reflAxis 1) y₂ (Equiv.swap 0 2)
    (fun i ↦ actCellIso (reflAxis 1) (σ_pn (Equiv.swap 0 2 i)))).2.1
  have hsym_iso := (su2_connSiteCumulant4_signedPerm4_shift_perm_and_scale
    (17 / 3) 3 6 (reflAxis 1) y₂ (Equiv.swap 0 2)
    (fun i ↦ σ_pn (Equiv.swap 0 2 i))).1
  have hsym_pm := (su2_connSiteCumulant4_signedPerm4_shift_perm_and_scale
    (17 / 3) 3 6 (reflAxis 1) y₂ (Equiv.swap 0 2) σ_pn).2.2.1
  have h1 : connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq (17 / 3) (cube4 6)
        (faithfulRescaledCubeField F₂ 3 (17 / 3) (cube4 6))
        (fun i ↦ actCellIso (reflAxis 1) (σ_pn (Equiv.swap 0 2 i)) + y₂) =
      81 * connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq (17 / 3) (cube4 6)
        (plaqCubeCellField F₂.wilsonPlaq) σ_pn := by
    rw [hsym_sc, hsym_sh, hsym_iso, hsym_pm]
    ring
  have hpn0 : connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 6)
      (plaqCubeCellField F₂.wilsonPlaq) σ_pn = 0 :=
    su2_zero_coupling_posNeg_cube_cumulant4_eq_zero (n := 3) le_rfl
      (σ := σ_pn) (k₀ := 0) (k₁ := 1) (k₂ := 4) (k₃ := 4)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simp [σ_pn, y₁]) (by simp [σ_pn, y₂]; rfl)
      (by simp [σ_pn, z₁]; rfl) (by simp [σ_pn, z₂]; rfl)
  have hrp := (su2_connSiteCumulant4_cellRefl0_quadruple_lower_bound
    (n := 3) (by decide : 0 < 3) (17 / 3) (y₁ := y₁) (y₂ := y₂) (k₁ := 0) (k₂ := 1)
    (by omega) (by omega) (by omega) (by omega)
    (by simp [y₁]) (by simp [y₂]; rfl)).2.2
  have hov := (su2_zero_coupling_overlapping_cumulant4_eq_one 6).2
  have hfoil := su2_refl_negHalf_foil_and_ising_sharpness
  exact ⟨h1, hpn0, hrp, ⟨_, hov⟩, ⟨_, hfoil.1, hfoil.2.1⟩⟩

end Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4DProbe
