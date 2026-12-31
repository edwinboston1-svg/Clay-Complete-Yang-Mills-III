/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

/-!
# Known-Answer Probe (`K1`–`K4`) for `Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D`

Exercises `RAUR1`–`RAUR5` on concrete falsifiable targets with zero proof holes, zero custom
axioms, and `LINTSET=1` compliance:
- `K1`: Exact Brillouin-zone evaluation `latLapSymbol4D (1 / 2) ![π, 0, 0, 0] = 8` paired with
  `0 ≤ π² - 8 ≤ π⁴ / 48` and `0 ≤ 1 / 8 - 1 / π² ≤ π² / 192`.
- `K2`: Concrete `SU(2)` instantiation of `invNormPow8_o4Invariant_and_contDiffAt_offDiagOpenShell`
  and `isOffDiagWithSep_pos_and_zero_trivial`.
- `K3`: Concrete `SUNGroup 2` (`SU(2)`) `ymExpect4D` instantiation of
  `su2_ymExpect4D_finiteRung_invariance_and_foils` at `M₁ = 2, K = id, s₁ = 1, m = 3`.
- `K4`: Concrete `SU(2)` instantiation of `hcoarse_af_iff_bare_hLat_af`.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

/-- **`K1` (`k1_brillouin_laplacian_and_green_symbol_concrete`):**
    Exact evaluation `latLapSymbol4D (1 / 2) ![π, 0, 0, 0] = 8` and Green-symbol bounds. -/
theorem k1_brillouin_laplacian_and_green_symbol_concrete :
    let p₀ : Spacetime4 := ![Real.pi, 0, 0, 0]
    latLapSymbol4D (1 / 2) p₀ = 8 ∧
    0 ≤ Real.pi ^ 2 - 8 ∧
    Real.pi ^ 2 - 8 ≤ Real.pi ^ 4 / 48 ∧
    0 ≤ (1 : ℝ) / 8 - 1 / Real.pi ^ 2 ∧
    (1 : ℝ) / 8 - 1 / Real.pi ^ 2 ≤ Real.pi ^ 2 / 192 := by
  intro p₀
  have hlap : latLapSymbol4D (1 / 2) p₀ = 8 := by
    unfold latLapSymbol4D latMomComp
    simp only [Fin.sum_univ_four, p₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have harg : (1 / 2 : ℝ) * Real.pi / 2 = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four]
    simp only [mul_zero, zero_div, Real.sin_zero]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc (2 * (Real.sqrt 2 / 2) / (1 / 2)) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2
        = 4 * (Real.sqrt 2) ^ 2 := by ring
      _ = 8 := by rw [hsq2]; norm_num
  have hns : euclidNormSq4 p₀ = Real.pi ^ 2 := by
    unfold euclidNormSq4
    simp only [Fin.sum_univ_four, p₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hbrill : ∀ μ : Fin 4, |(1 / 2 : ℝ) * p₀ μ| ≤ Real.pi := by
    rintro ⟨i, hi⟩
    interval_cases i
    · change |(1 / 2 : ℝ) * Real.pi| ≤ Real.pi
      rw [abs_of_pos (by positivity)]
      linarith [Real.pi_pos]
    · change |(1 / 2 : ℝ) * 0| ≤ Real.pi
      simp [Real.pi_pos.le]
    · change |(1 / 2 : ℝ) * 0| ≤ Real.pi
      simp [Real.pi_pos.le]
    · change |(1 / 2 : ℝ) * 0| ≤ Real.pi
      simp [Real.pi_pos.le]
  have hp_pos : 0 < euclidNormSq4 p₀ := by
    rw [hns]
    exact sq_pos_of_pos Real.pi_pos
  have hraur := lattice_fourier_symbol_o4_isotropy_and_brillouin_green_diff
  have h4d := hraur.2.1 (by norm_num : (0 : ℝ) < 1 / 2) p₀
  have hgr := hraur.2.2 (by norm_num : (0 : ℝ) < 1 / 2) hbrill hp_pos
  rw [hlap, hns] at h4d hgr
  refine ⟨hlap, h4d.1, ?_, hgr.2.1, ?_⟩
  · calc Real.pi ^ 2 - 8 ≤ ((1 / 2 : ℝ) ^ 2 / 12) * (Real.pi ^ 2) ^ 2 := h4d.2
      _ = Real.pi ^ 4 / 48 := by ring
  · calc (1 : ℝ) / 8 - 1 / Real.pi ^ 2 ≤ (Real.pi ^ 2 / 48) * (1 / 2 : ℝ) ^ 2 := hgr.2.2
      _ = Real.pi ^ 2 / 192 := by ring

/-- **`K2` (`k2_invNormPow8_and_zero_offDiag_concrete`):**
    Concrete `SU(2)` `invNormPow8` smoothness and `F_s = 0` `IsOffDiagWithSep` check. -/
theorem k2_invNormPow8_and_zero_offDiag_concrete
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN 2) :
    let K_su2 : SpacetimeN 2 → ℝ :=
      fun z ↦ cAFCube 2 4 3 / (euclidNormSq4 (z 0 - z 1)) ^ 4
    K_su2 (o4EquivN 2 Q x) = K_su2 x ∧
    (∀ y ∈ offDiagOpenShell4D 2 (1 / 2), ContDiffAt ℝ (2 : ℕ) K_su2 y) ∧
    ‖fderiv ℝ (fderiv ℝ
      (fun z : SpacetimeN 2 ↦
        schwartzO4N 2 Q⁻¹ (0 : OffDiagSchwartzSubmodule 2).1 z *
          ((K_su2 z : ℝ) : ℂ))) x‖ = 0 := by
  intro K_su2
  have h1 := invNormPow8_o4Invariant_and_contDiffAt_offDiagOpenShell
    (cAFCube 2 4 3) (by norm_num : (0 : ℝ) < 1 / 2)
  have hsep0 : IsOffDiagWithSep 2 1 1 (0 : OffDiagSchwartzSubmodule 2).1 :=
    ⟨one_pos, one_pos, fun _ hx ↦ (hx rfl).elim⟩
  have h0 := isOffDiagWithSep_pos_and_zero_trivial 2 hsep0 K_su2 Q
  exact ⟨h1.1 Q x, h1.2, h0.2.2.2 x⟩

/-- **`K3` (`k3_su2_ymExpect4D_iterCoarse_pushforward_and_foils`):**
    Concrete `SUNGroup 2` `ymExpect4D` instantiation at `M₁ = 2, K = id, s₁ = 1, m = 3`. -/
theorem k3_su2_ymExpect4D_iterCoarse_pushforward_and_foils
    (β : ℝ) (aSeq : ℕ → ℝ) (g : SignedPerm4) (x₂ : SpacetimeN 2) :
    let F₂ := sunFaithfulGaugeCarrier 2 (by decide)
    let N₃ := twoLoopTorusSide 2 id 3
    let Z₃ := canonicalCubeScale F₂.c_R (twoLoopSpacing 1 2) 3
    let φ₃ := faithfulRescaledCubeField F₂ Z₃ β (cube4 N₃)
    let Nc₃ := cube4 (uvCoarseSide 2 id 1 3)
    let φ_c := faithfulRescaledCubeField F₂ Z₃ β (scaleBox4D (3 - 1) Nc₃)
    siteCorrSites F₂.wilsonPlaq β (cube4 N₃) φ₃ 0 Fin.elim0 = 1 ∧
    siteCorrSites F₂.wilsonPlaq β (cube4 N₃) φ₃ 1 (fun _ ↦ 0) = 0 ∧
    iterCoarseSiteCorr (SUNGroup 2) F₂.wilsonPlaq aSeq β Nc₃ (3 - 1)
        (twoLoopSpacing 1 2 3) φ_c 2 x₂ =
      siteCorr F₂.wilsonPlaq β (cube4 N₃) (twoLoopSpacing 1 2 3) φ₃ 2 x₂ ∧
    cAFCube 2 4 3 = 9 / 7744 ∧
    cAFCubeUrsell4Const 2 4 3 = 81 / 239878144 ∧
    taxicabTwoPointKernel4D (o4EquivN 2 (SignedPerm4.toOrthogonal g) x₂) =
      taxicabTwoPointKernel4D x₂ ∧
    taxicabTwoPointKernel4D
        (o4EquivN 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
          ![0, ![1, 0, 0, 0]]) ≠
      taxicabTwoPointKernel4D ![0, ![1, 0, 0, 0]] := by
  have h := su2_ymExpect4D_finiteRung_invariance_and_foils β 2 id
    (by decide : 1 ≤ 3) aSeq g x₂
  exact ⟨h.1, h.2.1 0, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

/-- **`K4` (`k4_su2_hcoarse_af_iff_bare_hLat_af_check`):**
    Concrete `SU(2)` equivalence check on `hcoarse_af_iff_bare_hLat_af`. -/
theorem k4_su2_hcoarse_af_iff_bare_hLat_af_check (K : ℕ → ℕ) (β_sc : ℕ → ℝ) :
    let L₂ := sunIsCompactConnectedSimpleLieGroup 2 (by decide)
    let F₂ := sunFaithfulGaugeCarrier 2 (by decide)
    (∃ (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ),
      ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          let Nc_m := cube4 (uvCoarseSide 2 K s₁ m)
          let φ_coarse := faithfulRescaledCubeField F₂
            (canonicalCubeScale F₂.c_R (twoLoopSpacing 1 2) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |iterCoarseSiteCorr (SUNGroup 2) F₂.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
                (twoLoopSpacing 1 2 m) φ_coarse 2 x -
              twoPointRadialAF (cAFCube 2 F₂.c_R (simpleLieDim L₂))
                (euclidNorm4 (x 0 - x 1))| ≤ ε) ↔
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F₂.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide 2 K m))
              (twoLoopSpacing 1 2 m)
              (faithfulRescaledCubeField F₂
                (canonicalCubeScale F₂.c_R (twoLoopSpacing 1 2) m) (β_sc m)
                (cube4 (twoLoopTorusSide 2 K m))) 2 x -
            twoPointRadialAF (cAFCube 2 F₂.c_R (simpleLieDim L₂))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :=
  hcoarse_af_iff_bare_hLat_af (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
    (sunFaithfulGaugeCarrier 2 (by decide)) 1 2 K β_sc

end Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4DProbe
