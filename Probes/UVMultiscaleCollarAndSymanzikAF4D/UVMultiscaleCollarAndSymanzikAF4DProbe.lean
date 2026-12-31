/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D

set_option autoImplicit false

namespace Aperanton.UVMultiscaleCollarAndSymanzikAF4DProbe

open MeasureTheory Filter Topology Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D

noncomputable section

/-- `k1`: Concrete 4D harmonicity `-Δ greenLaplace4D z₀ = 0` and ordered-plane Wick evaluation
    `freeOrderedCurvSqTwoPoint 3 z₀ = 36 / π⁴` at `z₀ = ![1, 0, 0, 0]`. -/
theorem k1_green_harmonic_and_su2_free_wick :
    let z₀ : Spacetime4 := ![1, 0, 0, 0]
    (∑ α : Fin 4, greenLaplaceNegHess4D z₀ α α) = 0 ∧
    freeOrderedCurvSqTwoPoint 3 z₀ = 36 / Real.pi ^ 4 := by
  intro z₀
  have hns : TraceAmplitude.normSq z₀ = 1 := by
    unfold TraceAmplitude.normSq
    rw [Fin.sum_univ_four]
    simp [z₀]
  have hz : TraceAmplitude.normSq z₀ ≠ 0 := by rw [hns]; exact one_ne_zero
  refine ⟨(greenLaplace4D_derivs_harmonic_and_gluonCurvCov hz).2.2.1, ?_⟩
  rw [(freeOrderedCurvSqTwoPoint_eq_twelve_div_pi4 3 hz).1, hns]
  norm_num

/-- `k2`: Concrete `SU(2)` (`d = 2, c_R = 4, N_g = 3, Λ = 1`) 1-loop and Caswell–Jones 2-loop
    `r → 0⁺` derivation of `cAFCube 2 4 3 = 9 / 7744` (`π⁴` cancels identically). -/
theorem k2_su2_cAFCube_1loop_and_2loop :
    cAFCube 2 4 3 = 9 / 7744 ∧
    Tendsto (fun r : ℝ ↦
      r ^ 8 * (Real.log (1 / r)) ^ 2 * cubeFieldFreeWick1Loop 2 4 3 1 ![r, 0, 0, 0])
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (9 / 7744 : ℝ)) ∧
    Tendsto (fun r : ℝ ↦
      r ^ 8 * (Real.log (1 / r)) ^ 2 * cubeFieldFreeWick2Loop 2 4 3 1 ![r, 0, 0, 0])
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (9 / 7744 : ℝ)) ∧
    Tendsto (fun r : ℝ ↦
      cubeFieldFreeWick2Loop 2 4 3 1 ![r, 0, 0, 0] / twoPointRadialAF (9 / 7744 : ℝ) r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have h9 : cAFCube 2 4 3 = 9 / 7744 := by unfold cAFCube; norm_num
  have hd := cAFCube_first_principles_1loop_and_2loop_derivation
    (d := 2) (N_g := 3) (c_R := 4) (Λ := 1) le_rfl (by decide) (by norm_num) one_pos
  rw [h9] at hd
  exact ⟨h9, hd.2.1, hd.2.2.1, hd.2.2.2⟩

/-- `k3`: Pointwise `O(a²)` `cellIdx` step-function obstruction on `twoPointRadialAF 1` across
    `offDiagShell4D 2 1 ∩ ballN 2 2` along `a_lat m = (1 / 2) ^ m`. -/
theorem k3_no_pointwise_step_o2_on_radialAF :
    (∀ r : ℝ, 0 < r → ∃ d_r : ℝ, d_r < 0 ∧ HasDerivAt (twoPointRadialAF 1) d_r r) ∧
    ¬ ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 1,
      (∀ i : Fin 2, euclidNormSq4 (y i) ≤ (2 : ℝ) ^ 2) →
      |(0 : ℝ) - twoPointRadialAF 1 (euclidNorm4 (y 0 - y 1))| ≤
        C * ((1 / 2 : ℝ) ^ m) ^ 2 :=
  no_cellIdx_step_o2_approx_of_twoPointRadialAF (c_AF := 1) (δ := 1) (R := 2)
    one_pos one_pos (by norm_num) (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m)
    (fun m ↦ pow_pos (by norm_num) m) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)) (fun _ _ ↦ 0) (fun _ _ _ _ ↦ rfl)

/-- `k4`: Concrete `MeasurePreserving` cell-midpoint reflection `cellReflectN 1 2` on
    `SpacetimeN 2`. -/
theorem k4_cellReflectN_measurePreserving :
    MeasurePreserving (cellReflectN 1 2) volume volume ∧
    ∀ x : SpacetimeN 2, ‖x - cellMidpointN 1 2 x‖ ≤ 1 / 2 := by
  have h := measurePreserving_cellReflectN (a := 1) one_pos 2
  exact ⟨h.1, h.2.1⟩

/-- `k5`: Concrete 2-channel Hanson–Wright Gaussian Laplace MGF on `Fin 2 → ℝ` (`Q = 1`,
    `lam = 1 / 8`, `4 * (1 / 8) * 2 = 1 ≤ 1`) bounded by `10 / 3`. -/
theorem k5_two_channel_hanson_wright_mgf :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ℓ : Fin 2 → Fin 2 → ℝ := fun j ↦ Pi.single j 1
    0 < multidimGaussZ Q ∧
    (∫ v : Fin 2 → ℝ, Real.exp ((1 / 8 : ℝ) * |quadSumCentred Q ℓ v|) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q ≤ 10 / 3 := by
  intro Q ℓ
  have hQ : Q.IsHermitian := Matrix.isHermitian_one
  have hcoerc : ∀ v : Fin 2 → ℝ, (1 : ℝ) * (∑ i : Fin 2, (v i) ^ 2) ≤ quadFormMat Q v := by
    intro v
    rw [one_mul]
    unfold quadFormMat
    simp only [Q, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ sq (v i))
  have hsum_inv : (∑ j : Fin 2, quadFormMat Q⁻¹ (ℓ j)) = 2 := by
    have hQinv : Q⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := inv_one
    rw [hQinv, Fin.sum_univ_two]
    unfold quadFormMat
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ℓ]
    norm_num
  have hlam : 4 * (1 / 8 : ℝ) * (∑ j : Fin 2, quadFormMat Q⁻¹ (ℓ j)) ≤ 1 := by
    rw [hsum_inv]; norm_num
  have h := gaussian_multidim_quadSum_centred_subexp_mgf_le Q hQ one_pos hcoerc ℓ
    (by norm_num : (0 : ℝ) ≤ 1 / 8) hlam
  exact ⟨h.1, h.2.2.2.2⟩

/-- `k6`: Concrete two-sided foils (`d = 3 ≠ 4` non-harmonicity, corner `a² / 2 ≠ 0` vs midpoint
    `0`, and Hubbard–Stratonovich `lam = 1 / 2` non-integrability). -/
theorem k6_foils_concrete :
    (((3 : ℝ) - 4) / (2 * Real.pi ^ 2 * (1 : ℝ) ^ 4) ≠ 0) ∧
    ((∫ x in (0 : ℝ)..1, (x - 0)) = (1 : ℝ) ^ 2 / 2 ∧
      (1 : ℝ) ^ 2 / 2 ≠ 0 ∧
      (∫ x in (0 : ℝ)..1, (x - (1 : ℝ) / 2)) = 0) ∧
    ((4 * (1 / 2 : ℝ) * (1 : ℝ) > 1) ∧
      ¬ Integrable (fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t ^ 2))
        (volume : Measure ℝ)) :=
  d_ne_four_green_not_harmonic_and_corner_shift_o1_foils (d := 3) (by decide) one_pos one_pos

end

end Aperanton.UVMultiscaleCollarAndSymanzikAF4DProbe

#print axioms Aperanton.UVMultiscaleCollarAndSymanzikAF4DProbe.k1_green_harmonic_and_su2_free_wick
#print axioms Aperanton.UVMultiscaleCollarAndSymanzikAF4DProbe.k2_su2_cAFCube_1loop_and_2loop
#print axioms Aperanton.UVMultiscaleCollarAndSymanzikAF4DProbe.k3_no_pointwise_step_o2_on_radialAF
#print axioms Aperanton.UVMultiscaleCollarAndSymanzikAF4DProbe.k4_cellReflectN_measurePreserving
#print axioms Aperanton.UVMultiscaleCollarAndSymanzikAF4DProbe.k5_two_channel_hanson_wright_mgf
#print axioms Aperanton.UVMultiscaleCollarAndSymanzikAF4DProbe.k6_foils_concrete
