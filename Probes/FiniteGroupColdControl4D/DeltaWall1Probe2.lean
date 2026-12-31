import Aperanton.ClusterTraceInequality
import Aperanton.PerturbativeUVDriftCone4D
import Aperanton.CrossoverClusterBridge4D
import Aperanton.GroundedCubeScheduleWeld4D
import Aperanton.SeamResolventControl4D
import Aperanton.FiniteGroupColdControl4D
import Aperanton.AffineNodeUniversalDet
import Aperanton.CenterGroupLatticeBridge

/-!
  DeltaWall1Probe2.lean (written 2026-12-02).

  The landing's probe of the eight Delta-Wall I modules
  (`STDLIB/build/aperanton/delta_wall1/DeltaWall1Probe.lean`, of 2026-11-17) no longer compiles on
  the library: on 2026-11-21 declarations were removed from `GroundedCubeScheduleWeld4D` (its
  header, "WHAT WAS REMOVED ON 2026-11-21": it says six and lists eight names), and the probe's
  second statement and its proof name four of them (`log79_gt_four`, `hyperoctJet2D`,
  `pythagorean_345_hyperoctahedral_jet_anisotropy`,
  `su2_2d_torus_haar_partition_and_casimir_gap`).

  This text is that probe cut to the statements that still exist. K-DW1, K-DW3, K-DW4 are the
  landing's statements, unchanged. K-DW2 keeps four of its seven parts; the three parts that named
  removed declarations (`4 < log 79`, the Pythagorean jet residual `288`, the two-dimensional
  Casimir value `3 / 4`) are left out. Nothing is added.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.hashCommand false

namespace DeltaWall1Probe2

open Real Matrix Finset
open Aperanton.ClusterTrace Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CrossoverClusterBridge4D Aperanton.GroundedCubeScheduleWeld4D
open Aperanton.SeamResolventControl4D Aperanton.FiniteGroupColdControl4D
open Aperanton.AffineNodeUniversalDet Aperanton.CenterGroupLatticeBridge
open Aperanton.CentreDuality

/-- **K-DW1** (the landing's statement, unchanged). -/
theorem k_dw1_uv_and_budget :
    fibreCosh13 = 113 / 56 ∧
    fibreCosh13 - 2 = 1 / 56 ∧
    (Real.exp kappaInf + Real.exp (-kappaInf)) / 2 = 2 ∧
    (13 / 20 : ℝ) < kappaBanachUV ∧
    (15 / 2800 : ℝ) + (8 / 2800 + 8 / 2800) + 1 / 700 = 1 / 80 := by
  exact ⟨rfl, fibreCosh13_gt_two.2, cosh_kappaInf_eq_two, kappaBanachUV_gt_13_20.1,
    budget_split_31_2800.2.2⟩

/-- **K-DW2, cut** (four of the landing's seven parts): `exp(1/80) ≤ 25600 / 25281`,
`exp(1/80) - 1 < 1 / 79`, the barrier `3200 / 3121 ≤ (1 + S₁)² / (1 + S₁²)` on `[1/79, 79]`, and
the refutation at `S₁ = 200`. -/
theorem k_dw2_crossover_and_gdw1_refuted_cut :
    Real.exp (1 / 80 : ℝ) ≤ 25600 / 25281 ∧
    Real.exp (1 / 80 : ℝ) - 1 < 1 / 79 ∧
    (∀ S₁ : ℝ, 1 / 79 ≤ S₁ → S₁ ≤ 79 → 3200 / 3121 ≤ (1 + S₁) ^ 2 / (1 + S₁ ^ 2)) ∧
    (Real.log ((1 + (200 : ℝ)) ^ 2 / (1 + (200 : ℝ) ^ 2)) ≤ 1 / 80 ∧
      ¬ ((200 : ℝ) ≤ Real.exp (1 / 80) - 1)) := by
  refine ⟨exp_inv80_le_and_lt_inv79.1, exp_inv80_le_and_lt_inv79.2,
    fun S₁ h1 h2 ↦ (swap_ratio_gt_inv80_on_forbidden_window h1 h2).1, ?_⟩
  constructor
  · have hle : (1 + (200 : ℝ)) ^ 2 / (1 + (200 : ℝ) ^ 2) ≤ Real.exp (1 / 80) := by
      calc (1 + (200 : ℝ)) ^ 2 / (1 + (200 : ℝ) ^ 2)
          = 40401 / 40001 := by norm_num
        _ ≤ 1 + 1 / 80 := by norm_num
        _ ≤ Real.exp (1 / 80) := by linarith [Real.add_one_le_exp (1 / 80 : ℝ)]
    have hlog := Real.log_le_log (by norm_num) hle
    rwa [Real.log_exp] at hlog
  · linarith [exp_inv80_le_and_lt_inv79.2]

/-- **K-DW3** (the landing's statement, unchanged; its last two parts are this folder's module). -/
theorem k_dw3_seam_and_finite_sieve :
    seamDiscreteL2 2 = 1 / 24 ∧
    seamDiscreteL2 2 ≠ 1 / 12 ∧
    (∀ L : ℕ, 1 ≤ L →
      (3 / 1600 : ℝ) < (13 / 80 / (L : ℝ)) ^ 2 * seamHyperbolic L (13 / 80 / (L : ℝ))) ∧
    (1 / 80 : ℝ) < Real.log 8 ∧
    Real.log 8 < Real.log 92 := by
  refine ⟨forged_factor_two_refuted.1, by rw [forged_factor_two_refuted.1]; norm_num,
    fun L hL ↦ (rescaled_seam_exceeds_3_1600_budget L hL).2,
    log_eight_and_log_ninetyTwo_gt_cold_bar.1, log_eight_and_log_ninetyTwo_gt_cold_bar.2⟩

/-- **K-DW4** (the landing's statement, unchanged). -/
theorem k_dw4_cartan_bion_and_center :
    (Aperanton.AffineNode.f4T.transpose * Aperanton.AffineNode.f4Gram *
      Aperanton.AffineNode.f4T).det = 324 ∧
    (Aperanton.AffineNode.e8T.transpose * CartanMatrix.E 8 * Aperanton.AffineNode.e8T).det = 900 ∧
    ((edgeMatrix d4a d4parent).transpose * d4Cartan * edgeMatrix d4a d4parent).det = 144 ∧
    (edgeMatrix (![1, 1] : Fin 2 → ℤ) (![some 1, some 0] : Fin 2 → Option (Fin 2))).det = 0 ∧
    IsEmpty (((Fin 4 → ℤ) ⧸ colLattice d4CartanMat) ≃+
      ((Fin 5 → ℤ) ⧸ colLattice d5CartanMat)) := by
  exact ⟨f4_recovered_from_universal.2, e8_recovered_from_universal.2, d4_branched_bion_det,
    cycle_edgeMatrix_det_zero, spin8_vs_spin10_cartan_cokernels_noniso.2.2⟩

end DeltaWall1Probe2

#print axioms DeltaWall1Probe2.k_dw1_uv_and_budget
#print axioms DeltaWall1Probe2.k_dw2_crossover_and_gdw1_refuted_cut
#print axioms DeltaWall1Probe2.k_dw3_seam_and_finite_sieve
#print axioms DeltaWall1Probe2.k_dw4_cartan_bion_and_center
