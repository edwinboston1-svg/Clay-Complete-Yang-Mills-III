/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedSaddleCompositeOpRG4D

set_option autoImplicit false

namespace Aperanton.UVCurvedSaddleCompositeOpRG4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedSaddleCompositeOpRG4D

noncomputable section

/-- `k1`: Concrete `SU(2)` instantiation of `lieSchurSaddle_localBall_frobNorm_le` at `B = 0`
    (`r_loc = r_glob = 0`, `a = 8`) on `cube4 4`: `frobNorm (lieSchurSaddle ... 0 i).1 = 0`. -/
theorem k1_su2_localBall_saddle_zero
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (i : Site4D (cube4 4) × CellNonTreeIdx)
    (hi : siteInfDist (0 : Site4D (cube4 4)) i.1 ≤ 1) :
    frobNorm (lieSchurSaddle F_sc (cube4 4) 8 0 i).1 = 0 := by
  have h0_le : ∀ ℓ : Link4D (cube4 4),
      frobNorm (((0 : Link4D (cube4 4) → F_sc.lieAlg) ℓ)).1 ≤ 0 := fun _ ↦ by
    change frobNorm (0 : Matrix _ _ ℂ) ≤ 0
    rw [frobNorm_zero]
  have hb := lieSchurSaddle_localBall_frobNorm_le F_sc (Nc := cube4 4)
    (a := 8) (r_loc := 0) (r_glob := 0)
    (by norm_num) le_rfl le_rfl 0 (R_in := 1) (R_loc := 2) (by norm_num : 1 ≤ 2)
    (B := 0) h0_le (fun ℓ _ ↦ h0_le ℓ) hi
  have hnn := frobNorm_nonneg (lieSchurSaddle F_sc (cube4 4) 8 0 i).1
  linarith

/-- `k2`: Concrete `SU(2)` instantiation of `plaqCubeCellField_multiplicative_saddle_decomp` at
    `B = 0, φ = 0` (`U = 1`, `M_s = r_fluct = 0`): `saddleCubeQuad = 0` and exact tadpole
    cancellation holds across arbitrary coarse backgrounds `B₂`. -/
theorem k2_su2_saddle_decomp_vacuum_and_tadpole_cancel
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (B₂ : Link4D (cube4 2) → F_sc.lieAlg)
    (φ : Site4D (cube4 2) × CellNonTreeIdx → F_sc.lieAlg) :
    let hNf : ∀ μ : Fin 4, 2 * cube4 2 μ = 2 * cube4 2 μ := fun _ ↦ rfl
    saddleCubeQuad F_sc hNf 8 0 (0 : Site4D (fun μ ↦ 2 * cube4 2 μ)) = 0 ∧
    (saddleCubeQuad F_sc hNf 8 0 0 + saddleFluctCross F_sc hNf 8 0 φ 0 +
        fluctCubeQuad F_sc hNf φ 0) -
      (saddleCubeQuad F_sc hNf 8 B₂ 0 + saddleFluctCross F_sc hNf 8 B₂ φ 0 +
        fluctCubeQuad F_sc hNf φ 0) =
      (saddleCubeQuad F_sc hNf 8 0 0 - saddleCubeQuad F_sc hNf 8 B₂ 0) +
        (saddleFluctCross F_sc hNf 8 0 φ 0 - saddleFluctCross F_sc hNf 8 B₂ φ 0) := by
  intro hNf
  have hB0 : ∀ ℓ : Link4D (cube4 2),
      frobNorm (((0 : Link4D (cube4 2) → F_sc.lieAlg) ℓ)).1 ≤ 0 := fun _ ↦ by
    change frobNorm (0 : Matrix _ _ ℂ) ≤ 0
    rw [frobNorm_zero]
  have hφ0 : ∀ i : Site4D (cube4 2) × CellNonTreeIdx,
      frobNorm (((0 : Site4D (cube4 2) × CellNonTreeIdx → F_sc.lieAlg) i)).1 ≤ 0 := fun _ ↦ by
    change frobNorm (0 : Matrix _ _ ℂ) ≤ 0
    rw [frobNorm_zero]
  have hd := plaqCubeCellField_multiplicative_saddle_decomp (by decide : 2 ≤ 2) F_sc 8
    (0 : Site4D (fun μ ↦ 2 * cube4 2 μ)) (M_s := 0) (r_fluct := 0) le_rfl le_rfl (by norm_num)
    (B := 0)
    (fun i hi ↦ by
      have h0 := lieSchurSaddle_localBall_frobNorm_le F_sc (Nc := cube4 2)
        (a := 8) (r_loc := 0) (r_glob := 0) (by norm_num) le_rfl le_rfl
        (halfSite4D (0 : Site4D (fun μ ↦ 2 * cube4 2 μ))) (R_in := 5) (R_loc := 5) le_rfl
        (B := 0) hB0 (fun ℓ _ ↦ hB0 ℓ) hi
      linarith)
    (φ := 0) (fun i _ ↦ hφ0 i)
  have h0_eq : saddleCubeQuad F_sc hNf 8 0 0 = 0 := by linarith [hd.2.1, hd.2.2.1]
  refine ⟨h0_eq, ?_⟩
  ring

/-- `k3`: Concrete `SU(2)` instantiation of `iterTrajExpect_pyrCondExpect_absPow_gauge_inv` on
    `plaqCubeCellField C.wilsonPlaq 0`: `iterTrajExpect` of `|pyrCondExpect ...|^2` is invariant
    under every `g : Site4D (cube4 2) → SU2Group`. -/
theorem k3_su2_pyrCondExpect_moment_gauge_inv
    (C : CompactNonAbelianGaugeCarrier SU2Group 2)
    (g : Site4D (cube4 2) → SU2Group) (V : Link4D (cube4 2) → SU2Group) :
    let F_obs : (Link4D (scaleBox4D 1 (cube4 2)) → SU2Group) → ℝ :=
      plaqCubeCellField C.wilsonPlaq 0
    iterTrajExpect SU2Group C.wilsonPlaq (fun _ ↦ 8) 1 (cube4 2) 1 (gaugeTransform4D g V)
        (fun ω ↦ |pyrCondExpect SU2Group C.wilsonPlaq (fun _ ↦ 8) 1 2 1 1 0 F_obs
          (gaugeTransform4D g V) ω| ^ 2) =
      iterTrajExpect SU2Group C.wilsonPlaq (fun _ ↦ 8) 1 (cube4 2) 1 V
        (fun ω ↦ |pyrCondExpect SU2Group C.wilsonPlaq (fun _ ↦ 8) 1 2 1 1 0 F_obs V ω| ^ 2) := by
  intro F_obs
  have hginv : ∀ (g_top : Site4D (scaleBox4D 1 (cube4 2)) → SU2Group)
      (U : Link4D (scaleBox4D 1 (cube4 2)) → SU2Group),
      F_obs (gaugeTransform4D g_top U) = F_obs U := fun g_top U ↦ by
    dsimp only [F_obs]
    unfold plaqCubeCellField
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, C.wilsonPlaq_conj]
  exact (iterTrajExpect_pyrCondExpect_absPow_gauge_inv SU2Group C.continuous_wilsonPlaq
    C.wilsonPlaq_conj (fun _ ↦ 8) 1 2 1 1 2 0
    (continuous_plaqCubeCellField C.continuous_wilsonPlaq 0) hginv g V).2

/-- `k4`: Concrete evaluation of `unsubtracted_uv_tadpole_diverges_vs_coarse_curv_const` at
    `c_R = 1, ℓ_conf = 1, M₁ = 1, c_tad = 1, c_curv = 3, s = 0`. -/
theorem k4_uv_tadpole_foil_concrete :
    Tendsto
      (fun m : ℕ ↦
        canonicalCubeScale 1 (twoLoopSpacing 1 1) m * ((1 : ℝ) / ((m : ℝ) + 1)))
      atTop atTop ∧
    (∀ m : ℕ,
      canonicalCubeScale 1 (twoLoopSpacing 1 1) m *
          (3 * (twoLoopSpacing 1 1 m / twoLoopSpacing 1 1 0) ^ 4) =
        (1 : ℝ)⁻¹ * 3 * ((twoLoopSpacing 1 1 0)⁻¹) ^ 4) :=
  unsubtracted_uv_tadpole_diverges_vs_coarse_curv_const one_pos one_pos one_pos one_pos 3 0

end

end Aperanton.UVCurvedSaddleCompositeOpRG4DProbe
