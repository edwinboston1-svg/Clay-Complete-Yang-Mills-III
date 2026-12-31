/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockFibreWeld4D

/-!
# Known answers `K1`–`K6` for `Aperanton.IntraBlockFibreWeld4D`

Staked on the page `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
section 13.4 (commit `56249733b0`), before this file was written.

1. `K1` (`k1_wilson_pair_through_the_bridge`): Wilson's own pair satisfies the six hypotheses of
   `peierls_additive_dressedSwapDefect4D_bridge` (no blocking: `z = 1`, every dressing `0`), so
   the swap defect of the library is a dressed swap defect with two constants of size at most
   `1 / 2560` and `1 / 1280`. This is where the file meets `swapDefect4D`.
2. `K2` (`k2_cell_counts`): 49 non-tree bonds in a cell; 10584 non-tree labels in a spatial slice
   of side `3`.
3. `K3` (`k3_log_det_bound_at_unit_sharpness`): the bound on the doubled-cover difference of
   log-determinants at `a = β = 1`, `m = 0`, for every side at least `3`.
4. `K4` (`k4_gaussian_integral_on_fin`): on `Fin n`, the Gaussian integral of a symmetric matrix
   with a positive lower bound is `(√(2π))^n / √(det Q)`, and `det Q > 0`.
5. `K5` (`k5_L_wrap_min`): `512 ≤ L_wrap_min G L`, and the bound `1 / 5120` at that side.
6. `K6` (`k6_bridge_at_its_hypotheses`): the bridge on a general pair, with every hypothesis it
   takes written out.

The controls `Forged1`–`Forged4` repeat `K6`, `K2`, `K3` and `K4` with one bent piece each.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockFibreWeld4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.DressedBlockedTheory4D

/-- **K1:** Wilson's own pair through the bridge: the swap defect of the library is a dressed swap
    defect with two small constants. -/
theorem k1_wilson_pair_through_the_bridge
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    ∃ c_h c_f : ℝ, |c_h| ≤ 1 / 2560 ∧ |c_f| ≤ 1 / 1280 ∧
      swapDefect4D G s β L =
        dressedSwapDefect4D G s β 0 L (fun _ ↦ 0 + (0 + c_h)) (fun _ ↦ 0 + (0 + c_f)) := by
  have hZnn : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (K : (Link4D N → G) → ℝ),
      0 ≤ dressedPartition4D G s β 0 N K := by
    intro N _ K
    unfold dressedPartition4D
    refine MeasureTheory.integral_nonneg fun U ↦ ?_
    exact mul_nonneg (wilsonBoltzmann4D_pos s β U).le (Real.exp_pos _).le
  have hPh : ∀ U : Link4D (boxHalf4D L) → G,
      wilsonBoltzmann4D s β U =
        1 * dressedBoltzmann4D s β 0 (fun _ ↦ (0 : ℝ) + 0) U + 0 := fun U ↦ by
    simp [dressedBoltzmann4D, symanzikPolymerTilt]
  have hPf : ∀ V : Link4D (boxFull4D L) → G,
      wilsonBoltzmann4D s β V =
        1 ^ 2 * dressedBoltzmann4D s β 0 (fun _ ↦ (0 : ℝ) + 0) V + 0 := fun V ↦ by
    simp [dressedBoltzmann4D, symanzikPolymerTilt]
  have hEh : |∫ _U : Link4D (boxHalf4D L) → G, (0 : ℝ) ∂(linkHaar4D G (boxHalf4D L))| ≤
      (1 / 5120 : ℝ) *
        (1 * dressedPartition4D G s β 0 (boxHalf4D L) (fun _ ↦ (0 : ℝ) + 0)) := by
    rw [MeasureTheory.integral_zero, abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg zero_le_one (hZnn _ _))
  have hEf : |∫ _V : Link4D (boxFull4D L) → G, (0 : ℝ) ∂(linkHaar4D G (boxFull4D L))| ≤
      (1 / 2560 : ℝ) *
        (1 ^ 2 * dressedPartition4D G s β 0 (boxFull4D L) (fun _ ↦ (0 : ℝ) + 0)) := by
    rw [MeasureTheory.integral_zero, abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hZnn _ _))
  obtain ⟨c_h, c_f, hch, hcf, _, _, _, _, heq⟩ :=
    peierls_additive_dressedSwapDefect4D_bridge G hs β 0 (L_cur := L)
      (P_half := wilsonBoltzmann4D s β) (continuous_wilsonBoltzmann4D G hs β)
      (P_full := wilsonBoltzmann4D s β) (continuous_wilsonBoltzmann4D G hs β)
      (K_base_h := fun _ ↦ 0) (R_wrap_h := fun _ ↦ 0) (E_lf_h := fun _ ↦ 0)
      (K_base_f := fun _ ↦ 0) (R_wrap_f := fun _ ↦ 0) (E_lf_f := fun _ ↦ 0)
      continuous_const continuous_const continuous_const continuous_const
      (z_half := 1) one_pos hPh hPf (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hEh hEf
  exact ⟨c_h, c_f, hch, hcf, (pairDefect_wilsonPair G hs hβ L).symm.trans heq⟩

/-- **K2:** the counts of non-tree bonds. -/
theorem k2_cell_counts :
    Fintype.card CellNonTreeIdx = 49 ∧ Fintype.card (SpatialCellNonTree 3) = 10584 :=
  ⟨card_cellNonTreeIdx.1, (card_spatialCellNonTree 3).trans (by norm_num)⟩

/-- **K3:** the doubled-cover bound on the log-determinants at `a = β = 1`, `m = 0`. -/
theorem k3_log_det_bound_at_unit_sharpness
    {L_c : ℕ} [NeZero L_c] (hLc : 3 ≤ L_c) (d_G : ℕ) :
    |(d_G : ℝ) *
        (2 * (-(1 / 2 : ℝ) *
            Real.log ((1 : ℝ) • nonTreeHessMat (boxHalf4D L_c) 1 + (0 : ℝ) • 1).det) -
          (-(1 / 2 : ℝ) *
            Real.log ((1 : ℝ) • nonTreeHessMat (boxFull4D L_c) 1 + (0 : ℝ) • 1).det))| ≤
      784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor 1) ^ L_c /
        (1 - nonTreeContractionFactor 1) :=
  (doubled_cover_nonTreeHess_log_det_diff_le hLc d_G one_pos one_pos le_rfl).2.2

/-- **K4:** the Gaussian integral on `Fin n`. -/
theorem k4_gaussian_integral_on_fin (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : Fin n → ℝ, c_min * (∑ i : Fin n, (v i) ^ 2) ≤ quadFormMat Q v) :
    0 < Q.det ∧
    multidimGaussZ Q = (Real.sqrt (2 * Real.pi)) ^ n / Real.sqrt Q.det := by
  obtain ⟨hdet, _, hZ⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  rw [Fintype.card_fin] at hZ
  exact ⟨hdet, hZ⟩

/-- **K5:** the side `L_wrap_min` is at least `512`, and the Gaussian wrap error at that side is
    at most `1 / 5120`. -/
theorem k5_L_wrap_min
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    512 ≤ L_wrap_min G L ∧
    784 * (PerturbativeUVDriftCone4D.lieDimOf G L : ℝ) * (L_wrap_min G L : ℝ) ^ 3 *
        (nonTreeContractionFactor 1) ^ (L_wrap_min G L) /
      (1 - nonTreeContractionFactor 1) ≤ 1 / 5120 :=
  ⟨(L_wrap_min_ge_512_and_gauss_wrap_le G L).1,
    (L_wrap_min_ge_512_and_gauss_wrap_le G L).2 _ le_rfl⟩

/-- **K6:** the bridge on a general pair, at its six hypotheses. -/
theorem k6_bridge_at_its_hypotheses
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {L_cur : ℕ} [NeZero L_cur]
    {P_half : (Link4D (boxHalf4D L_cur) → G) → ℝ} (hPh_cont : Continuous P_half)
    {P_full : (Link4D (boxFull4D L_cur) → G) → ℝ} (hPf_cont : Continuous P_full)
    {K_base_h R_wrap_h E_lf_h : (Link4D (boxHalf4D L_cur) → G) → ℝ}
    {K_base_f R_wrap_f E_lf_f : (Link4D (boxFull4D L_cur) → G) → ℝ}
    (hKb_h_cont : Continuous K_base_h) (hRw_h_cont : Continuous R_wrap_h)
    (hKb_f_cont : Continuous K_base_f) (hRw_f_cont : Continuous R_wrap_f)
    {z_half : ℝ} (hz_half : 0 < z_half)
    (hPh_eq : ∀ U : Link4D (boxHalf4D L_cur) → G,
      P_half U = z_half * dressedBoltzmann4D s β c_rect (fun U' ↦ K_base_h U' + R_wrap_h U') U +
        E_lf_h U)
    (hPf_eq : ∀ V : Link4D (boxFull4D L_cur) → G,
      P_full V = z_half ^ 2 *
        dressedBoltzmann4D s β c_rect (fun V' ↦ K_base_f V' + R_wrap_f V') V + E_lf_f V)
    (hRw_h_bd : ∀ U, |R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ V, |R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_bd : |∫ U, E_lf_h U ∂(linkHaar4D G (boxHalf4D L_cur))| ≤
      (1 / 5120 : ℝ) * (z_half *
        dressedPartition4D G s β c_rect (boxHalf4D L_cur) (fun U' ↦ K_base_h U' + R_wrap_h U')))
    (hElf_f_bd : |∫ V, E_lf_f V ∂(linkHaar4D G (boxFull4D L_cur))| ≤
      (1 / 2560 : ℝ) * (z_half ^ 2 *
        dressedPartition4D G s β c_rect (boxFull4D L_cur)
          (fun V' ↦ K_base_f V' + R_wrap_f V'))) :
    ∃ c_h c_f : ℝ,
      pairDefect G ⟨P_half, P_full, hPh_cont, hPf_cont⟩ =
        dressedSwapDefect4D G s β c_rect L_cur
          (fun U ↦ K_base_h U + (R_wrap_h U + c_h))
          (fun V ↦ K_base_f V + (R_wrap_f V + c_f)) := by
  obtain ⟨c_h, c_f, _, _, _, _, _, _, heq⟩ :=
    peierls_additive_dressedSwapDefect4D_bridge G hs β c_rect hPh_cont hPf_cont hKb_h_cont
      hRw_h_cont hKb_f_cont hRw_f_cont hz_half hPh_eq hPf_eq hRw_h_bd hRw_f_bd hElf_h_bd
      hElf_f_bd
  exact ⟨c_h, c_f, heq⟩

end Aperanton.IntraBlockFibreWeld4DProbe
