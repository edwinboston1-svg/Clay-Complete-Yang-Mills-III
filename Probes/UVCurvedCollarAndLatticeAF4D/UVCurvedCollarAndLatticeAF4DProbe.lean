/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedCollarAndLatticeAF4D

set_option autoImplicit false

namespace Aperanton.UVCurvedCollarAndLatticeAF4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.UVCurvedCollarAndLatticeAF4D

noncomputable section

/-- `k1`: Concrete `2 × 2` block identity matrix `Q = 1` on `Unit ⊕ Unit`: `schurBndMat 1 = 1`
    and conditional interior quadratic expectation is independent of boundary data (`= 1`). -/
theorem k1_identity_block_schur_and_condExpect :
    let Q : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := 1
    let u_int : Unit → Unit → ℝ := fun _ _ ↦ 1
    (blockQuadII Q).IsHermitian ∧
    schurBndMat Q () () = 1 ∧
    gaussBlockCondQuad Q u_int (fun _ ↦ 2) = 1 ∧
    gaussBlockMeanQuad Q u_int = 1 := by
  intro Q u_int
  have hQ : Q.IsHermitian := Matrix.isHermitian_one
  have hcoerc : ∀ z : Unit ⊕ Unit → ℝ,
      (1 : ℝ) * (∑ k : Unit ⊕ Unit, (z k) ^ 2) ≤ quadFormMat Q z := by
    intro z
    rw [one_mul]
    unfold quadFormMat
    simp only [Q, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ sq (z k))
  have hsp := schurBndMat_coercive_and_quadForm_split Q hQ one_pos hcoerc
  have hII : blockQuadII Q = (1 : Matrix Unit Unit ℝ) := by ext ⟨⟩ ⟨⟩; rfl
  have hBI : blockQuadBI Q = 0 := by ext ⟨⟩ ⟨⟩; rfl
  have hIB : blockQuadIB Q = 0 := by ext ⟨⟩ ⟨⟩; rfl
  have hS : schurBndMat Q = (1 : Matrix Unit Unit ℝ) := by
    unfold schurBndMat
    rw [hII, hBI, hIB, inv_one]
    ext ⟨⟩ ⟨⟩
    simp [blockQuadBB, Q]
  have hchan : schurCollarChan Q (u_int ()) = 0 := by
    unfold schurCollarChan
    rw [hBI, Matrix.zero_mulVec]
  have hcond := gaussian_block_condExpect_quadSum_eq_quadSumCentred Q hQ one_pos hcoerc u_int
  have hc_val : gaussBlockCondQuad Q u_int (fun _ ↦ 2) = 1 := by
    rw [hcond.1 (fun _ ↦ 2), Fintype.sum_unique, Fintype.sum_unique, hchan, hII, inv_one,
      zero_dotProduct]
    unfold quadFormMat u_int
    simp
  have hm_val : gaussBlockMeanQuad Q u_int = 1 := by
    rw [hcond.2.1, Fintype.sum_unique, Fintype.sum_unique, hchan, hS, hII, inv_one]
    unfold quadFormMat u_int
    simp
  exact ⟨hsp.1, by rw [hS]; rfl, hc_val, hm_val⟩

/-- `k2`: Concrete 1D Gaussian second moment `E_1[(3 v)²] = 9`. -/
theorem k2_second_gauss_moment_one_dim :
    (∫ v : Unit → ℝ, (dotProduct (fun _ ↦ (3 : ℝ)) v) ^ 2 *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat (1 : Matrix Unit Unit ℝ) v)) /
      multidimGaussZ (1 : Matrix Unit Unit ℝ) = 9 := by
  have hcoerc : ∀ v : Unit → ℝ,
      (1 : ℝ) * (∑ i : Unit, (v i) ^ 2) ≤ quadFormMat (1 : Matrix Unit Unit ℝ) v := by
    intro v
    rw [one_mul]
    unfold quadFormMat
    simp [sq]
  have hm := (gaussian_multidim_dotProduct_sq_expect_eq (1 : Matrix Unit Unit ℝ)
    Matrix.isHermitian_one one_pos hcoerc (fun _ ↦ 3)).2
  rw [hm, inv_one]
  unfold quadFormMat
  simp
  norm_num

/-- `k3`: Concrete `SU(2)` instantiation of `twoLoopTorusSide_plaqSet_largeField_le` on
    `cube4 (twoLoopTorusSide 1 id m)` (`ymExpect4D SU2Group`). -/
theorem k3_su2_twoLoopTorusSide_plaqSet_largeField :
    ∃ C_lf : ℝ, 0 < C_lf ∧
      ∀ (m R : ℕ) {β : ℝ}, 1 ≤ β →
      ∀ (P_ball : Finset (Plaquette4D (cube4 (twoLoopTorusSide 1 id m)))),
        (P_ball.card : ℝ) ≤ 6 * ((R : ℝ) + 1) ^ 4 →
        (R : ℝ) ≤ ((1 : ℝ) / (4 * kappaBanachUV)) * β →
        ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (cube4 (twoLoopTorusSide 1 id m))
            ((plaqSetSmallField4D su2IsCompactConnectedSimpleLieGroup P_ball 1)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  obtain ⟨C_lf, hC_pos, hbnd⟩ := twoLoopTorusSide_plaqSet_largeField_le
    su2IsCompactConnectedSimpleLieGroup (M₁ := 1) id (δ_p := 1) (C_card := 6)
    one_pos (by norm_num)
  exact ⟨C_lf, hC_pos, fun m R {β} hβ P_ball hcard hwin ↦ (hbnd m R hβ P_ball hcard hwin).2⟩

/-- `k4`: Concrete two-sided foils (`R_collar = 0` Schur sensitivity `= 1 > 0` and coincident-cell
    `Z_m² * var_m` divergence for `Z_m = m`, `var_m = 1`). -/
theorem k4_foils_zero_collar_and_diag_divergence :
    (let Q0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := fun x y ↦
      match x, y with
      | Sum.inl (), Sum.inl () => 1
      | Sum.inl (), Sum.inr () => 1
      | Sum.inr (), Sum.inl () => 1
      | Sum.inr (), Sum.inr () => 2
     (0 : ℝ) < quadFormMat (schurBndMat Q0)⁻¹ (schurCollarChan Q0 (fun _ ↦ 1))) ∧
    Tendsto (fun m : ℕ ↦ ((m : ℝ)) ^ 2 * (1 : ℝ)) atTop atTop := by
  have hf := schur_zero_dist_vs_collar_and_diag_siteCorrSites_foils
  exact ⟨hf.1.2.2.2, hf.2 one_pos tendsto_natCast_atTop_atTop (fun _ ↦ le_rfl)⟩

end

end Aperanton.UVCurvedCollarAndLatticeAF4DProbe

#print axioms Aperanton.UVCurvedCollarAndLatticeAF4DProbe.k1_identity_block_schur_and_condExpect
#print axioms Aperanton.UVCurvedCollarAndLatticeAF4DProbe.k2_second_gauss_moment_one_dim
#print axioms Aperanton.UVCurvedCollarAndLatticeAF4DProbe.k3_su2_twoLoopTorusSide_plaqSet_largeField
#print axioms Aperanton.UVCurvedCollarAndLatticeAF4DProbe.k4_foils_zero_collar_and_diag_divergence
