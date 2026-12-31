/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D
import Aperanton.GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D
import Aperanton.ObstructionsAAndBFrontier4D

/-!
# Massive fluctuation covariance peeling to every depth, Price–Kahane integration by parts,
# and volume-free marginal moment bounds

Namespace `Aperanton.MassiveCovarianceClusterPeelingAndCombesThomasDecay4D`.

Roots 1401 and 1402 peel off-block entries of the precision matrix `H` inside
`exp (-(1/2) vᵀ H v)`. At large gauge coupling `β`, the intra-block fluctuation Hessian
`H = β H₀` has off-block entries of size `O(β)`, whereas its inverse — the massive fluctuation
covariance `S = H⁻¹ = β⁻¹ H₀⁻¹` — decays exponentially across cells with small parameter `β⁻¹`
by discrete Combes–Thomas (`combes_thomas_exp_decay`, Root 1362).

This module shifts Gaussian cluster peeling from the precision matrix `H` to the massive
fluctuation covariance `S = H⁻¹`:

## What it proves
* `CovBand`, `covBand_inv`, `abs_entry_le_of_covBand`: a symmetric matrix `S` in the positive
  spectral band `c_lo ‖v‖² ≤ vᵀ S v ≤ c_hi ‖v‖²` (`0 < c_lo ≤ c_hi`) is invertible with
  `0 < S.det`, its inverse `S⁻¹` lies in `CovBand c_hi⁻¹ c_lo⁻¹`, and `|S i j| ≤ c_hi`.
* `covBand_scaleCross`, `covPinch`, `covBand_covPinch`, `inv_block_eq_zero_cross`: scaling
  off-entries of a covariance matrix `S` between `U` and `Uᶜ` by `t ∈ [0, 1]` preserves
  `CovBand c_lo c_hi` uniformly at every scale `t` by block-projection convexity; a
  block-diagonal invertible matrix has a block-diagonal inverse.
* `covNorm`, `covExpect`, `integral_gauss_eq_covNorm_mul_covExpect`, `covExpect_const`,
  `covExpect_block_split`: exact separation of the 1-loop Gaussian determinant normalizer
  `covNorm S` from the normalized covariance expectation `covExpect S Φ`, with
  `covExpect S 1 = 1` and factorization on decoupled blocks.
* `covExpect_marginal_eq`, `covExpect_congr_matrix`, `covExpect_exp_subquad_le`,
  `covBlockConst`, `abs_covExpect_le_of_blockDom`: exact Schur-complement marginalization of
  `covExpect S Φ` onto any coordinate subset `U` (`DepOn Φ U`), proving the `|I|`-independent
  and `c_lo`-independent exponential moment bound
  `covExpect S (exp ((1 / (4 c_hi)) ∑_{i ∈ U} v_i²)) ≤ (√2)^|U|` and the volume-free block
  polynomial bound on any cluster `X`.
* `coordDirDeriv`, `itCoordD`, `SmoothPolyGrowth`, `stein_gaussian_ibp`,
  `hasDerivAt_covExpect_line`, `covExpect_first_peeling_step`: Stein's Gaussian
  integration-by-parts identity and the Price–Kahane covariance derivative formula along
  `S₀ + t • Δ`, yielding the single-step covariance peeling formula with derivative pair
  operator `coordDirDeriv u Φ * coordDirDeriv w Ψ`.
* `covPartFn`, `covAct`, `covAct_eq_of_card_le`, `covAct_bound_and_continuous`,
  `covPeeling_identity`, `covPolymerAct`, `covPartFn_peel_at`, `covPartFn_cluster_expansion`,
  `covPolymerAct_eq_zero_of_const`: all-depth massive-covariance cluster peeling discharging
  `bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum`, with all multi-block cluster
  activities identically zero on constant (free-Gaussian) factors.
-/

set_option autoImplicit false

namespace Aperanton.MassiveCovarianceClusterPeelingAndCombesThomasDecay4D

open MeasureTheory Filter Topology Matrix
open scoped BigOperators ContDiff
open Aperanton.BalabanMultiscaleDescent4D (quadFormMat)
open Aperanton.DressedBlockedTheory4D (multidimGaussZ gaussian_multidim_integral_eq_det)
open Aperanton.ObstructionsAAndBFrontier4D (coercive_symm_invertible)
open Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
open Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D
open Aperanton.GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D (bsq bsq_nonneg
  sum_coords_eq_sum_blocks prod_coords_eq_prod_blocks sum_sq_coords BlockDom)
open Aperanton.BrydgesKennedyForestFormulaAndSmallFieldCluster4D (bkarPartitions
  bkarHardCoreConfigs bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum)

noncomputable section

/-! ## Section 1. Positive-definite covariance band and block-projection convexity -/

section CovarianceBand

variable {I : Type*} [Fintype I]

/-- Two-sided spectral band for a symmetric covariance matrix `S`:
    `0 < c_lo ≤ c_hi` and `c_lo ‖v‖² ≤ vᵀ S v ≤ c_hi ‖v‖²` for every `v`. -/
structure CovBand (c_lo c_hi : ℝ) (S : Matrix I I ℝ) : Prop where
  hlo_pos : 0 < c_lo
  hle : c_lo ≤ c_hi
  hsymm : S.IsSymm
  hlower : ∀ v : I → ℝ, c_lo * (∑ i, (v i) ^ 2) ≤ quadFormMat S v
  hupper : ∀ v : I → ℝ, quadFormMat S v ≤ c_hi * (∑ i, (v i) ^ 2)

/-- `quadFormMat S v` agrees with `dotProduct v (S.mulVec v)`. -/
theorem quadFormMat_eq_dotProduct_mulVec (S : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat S v = dotProduct v (S.mulVec v) := by
  unfold quadFormMat dotProduct Matrix.mulVec
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [Fintype I] in
/-- Elementwise symmetry `S i j = S j i` from `S.IsSymm`. -/
theorem isSymm_apply {S : Matrix I I ℝ} (hS : S.IsSymm) (i j : I) : S i j = S j i := by
  simpa using congrFun (congrFun hS j) i

omit [Fintype I] in
/-- Every symmetric real matrix is `IsHermitian`. -/
theorem isHermitian_of_isSymm {S : Matrix I I ℝ} (hS : S.IsSymm) : S.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS

/-- Entrywise bound `|S i j| ≤ c_hi` for any matrix in `CovBand c_lo c_hi`. -/
theorem abs_entry_le_of_covBand {c_lo c_hi : ℝ} {S : Matrix I I ℝ}
    (hS : CovBand c_lo c_hi S) (i j : I) : |S i j| ≤ c_hi := by
  classical
  have hsingle_q : ∀ a : I, quadFormMat S (Pi.single a 1) = S a a := by
    intro a
    unfold quadFormMat
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Pi.single_eq_of_ne hka]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro k _ hka
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Pi.single_eq_of_ne hka]
    · intro h; exact absurd (Finset.mem_univ a) h
  by_cases hij : i = j
  · subst hij
    let e : I → ℝ := Pi.single i 1
    have hlo := hS.hlower e
    have hhi := hS.hupper e
    have he2 : (∑ k : I, (e k) ^ 2) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro k _ hki; simp [e, Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [he2, hsingle_q i, mul_one] at hlo hhi
    rw [abs_le]
    exact ⟨by linarith [hS.hlo_pos], hhi⟩
  · let vp : I → ℝ := Pi.single i 1 + Pi.single j 1
    let vm : I → ℝ := Pi.single i 1 - Pi.single j 1
    have hnorm_p : (∑ k : I, (vp k) ^ 2) = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ (Finset.univ : Finset I).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hrest : ∑ k ∈ ((Finset.univ : Finset I).erase i).erase j, (vp k) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [vp, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      rw [hrest]
      simp [vp, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
      norm_num
    have hnorm_m : (∑ k : I, (vm k) ^ 2) = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ (Finset.univ : Finset I).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hrest : ∑ k ∈ ((Finset.univ : Finset I).erase i).erase j, (vm k) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [vm, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      rw [hrest]
      simp [vm, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
      norm_num
    have hbilin : ∀ a b : I, dotProduct (Pi.single a (1 : ℝ)) (S.mulVec (Pi.single b 1)) =
        S a b := by
      intro a b
      unfold dotProduct Matrix.mulVec
      rw [Finset.sum_eq_single a]
      · simp only [Pi.single_eq_same, one_mul]
        unfold dotProduct
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [Pi.single_eq_of_ne hkb]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro k _ hka; simp [Pi.single_eq_of_ne hka]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hdiff : quadFormMat S vp - quadFormMat S vm = 4 * S i j := by
      rw [quadFormMat_eq_dotProduct_mulVec S vp, quadFormMat_eq_dotProduct_mulVec S vm]
      dsimp [vp, vm]
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_add, dotProduct_sub, dotProduct_sub,
        hbilin i i, hbilin i j, hbilin j i, hbilin j j, isSymm_apply hS.hsymm j i]
      ring
    have hp_lo : 0 ≤ quadFormMat S vp :=
      le_trans (mul_nonneg hS.hlo_pos.le (by rw [hnorm_p]; norm_num)) (hS.hlower vp)
    have hm_lo : 0 ≤ quadFormMat S vm :=
      le_trans (mul_nonneg hS.hlo_pos.le (by rw [hnorm_m]; norm_num)) (hS.hlower vm)
    have hp_hi : quadFormMat S vp ≤ 2 * c_hi := by
      have h := hS.hupper vp; rw [hnorm_p] at h; linarith
    have hm_hi : quadFormMat S vm ≤ 2 * c_hi := by
      have h := hS.hupper vm; rw [hnorm_m] at h; linarith
    rw [abs_le]
    constructor <;> linarith

/-- **Inversion of a matrix in `CovBand c_lo c_hi`:** `0 < S.det`, `S * S⁻¹ = 1`, `S⁻¹ * S = 1`,
    and `S⁻¹` lies in `CovBand c_hi⁻¹ c_lo⁻¹`. -/
theorem covBand_inv [DecidableEq I] {c_lo c_hi : ℝ} {S : Matrix I I ℝ}
    (hS : CovBand c_lo c_hi S) :
    0 < S.det ∧ S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 ∧ CovBand c_hi⁻¹ c_lo⁻¹ S⁻¹ := by
  have hcoer_dot : ∀ v : I → ℝ, c_lo * dotProduct v v ≤ dotProduct v (S.mulVec v) := by
    intro v
    have h := hS.hlower v
    rw [quadFormMat_eq_dotProduct_mulVec] at h
    have hv : dotProduct v v = ∑ i, (v i) ^ 2 := by
      unfold dotProduct; refine Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm
    rwa [hv]
  obtain ⟨_, hSR, hSL⟩ := coercive_symm_invertible hS.hlo_pos hcoer_dot
  obtain ⟨hdet_pos, _, _⟩ :=
    gaussian_multidim_integral_eq_det S (isHermitian_of_isSymm hS.hsymm) hS.hlo_pos hS.hlower
  have hchi_pos : 0 < c_hi := lt_of_lt_of_le hS.hlo_pos hS.hle
  have hinv_symm : S⁻¹.IsSymm := by
    change S⁻¹ᵀ = S⁻¹
    calc S⁻¹ᵀ = S⁻¹ᵀ * (S * S⁻¹) := by rw [hSR, Matrix.mul_one]
      _ = (S⁻¹ᵀ * Sᵀ) * S⁻¹ := by rw [hS.hsymm.eq, Matrix.mul_assoc]
      _ = (S * S⁻¹)ᵀ * S⁻¹ := by rw [Matrix.transpose_mul]
      _ = S⁻¹ := by rw [hSR, Matrix.transpose_one, Matrix.one_mul]
  obtain ⟨U, hUhU, hUUh, hspec⟩ :=
    Aperanton.ClusterTrace.spectral_data S (isHermitian_of_isSymm hS.hsymm)
  have hUt : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt ▸ hUhU
  have hUUt : U * Uᵀ = 1 := hUt ▸ hUUh
  set lam : I → ℝ := (isHermitian_of_isSymm hS.hsymm).eigenvalues
  have hS_diag : S = U * Matrix.diagonal lam * Uᵀ := hUt ▸ hspec
  have hlam_bounds : ∀ i : I, c_lo ≤ lam i ∧ lam i ≤ c_hi := by
    intro i
    let ei : I → ℝ := Pi.single i 1
    have h1 := hS.hlower (U.mulVec ei)
    have h2 := hS.hupper (U.mulVec ei)
    have hnorm_Uei : (∑ k, ((U.mulVec ei) k) ^ 2) = 1 := by
      have hd : (∑ k, ((U.mulVec ei) k) ^ 2) = dotProduct (U.mulVec ei) (U.mulVec ei) := by
        unfold dotProduct; refine Finset.sum_congr rfl fun k _ ↦ sq _
      rw [hd]
      have hdot : dotProduct (U.mulVec ei) (U.mulVec ei) =
          dotProduct ei ((Uᵀ * U).mulVec ei) := by
        unfold dotProduct Matrix.mulVec Matrix.transpose
        simp only [Matrix.of_apply, Matrix.mul_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdot, hUtU, Matrix.one_mulVec]
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro k _ hki; simp [ei, Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hq_Uei : quadFormMat S (U.mulVec ei) = lam i := by
      rw [quadFormMat_eq_dotProduct_mulVec, hS_diag]
      have hmul1 : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec ei) =
          U.mulVec ((Matrix.diagonal lam).mulVec ei) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      rw [hmul1]
      have hdot : dotProduct (U.mulVec ei) (U.mulVec ((Matrix.diagonal lam).mulVec ei)) =
          dotProduct ei ((Uᵀ * U).mulVec ((Matrix.diagonal lam).mulVec ei)) := by
        unfold dotProduct Matrix.mulVec Matrix.transpose
        simp only [Matrix.of_apply, Matrix.mul_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdot, hUtU, Matrix.one_mulVec]
      unfold dotProduct Matrix.mulVec
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro k _ hki; simp [ei, Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hnorm_Uei, mul_one, hq_Uei] at h1 h2
    exact ⟨h1, h2⟩
  have hSinv_diag : S⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
    have hcheck : S * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ) = 1 := by
      rw [hS_diag]
      calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ)
          = U * (Matrix.diagonal lam *
              ((Uᵀ * U) * Matrix.diagonal (fun i ↦ (lam i)⁻¹))) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.one_mul]
        _ = U * 1 * Uᵀ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              have hpos : 0 < lam i := lt_of_lt_of_le hS.hlo_pos (hlam_bounds i).1
              simp [mul_inv_cancel₀ hpos.ne']
            · simp [hij]
        _ = 1 := by rw [Matrix.mul_one, hUUt]
    calc S⁻¹ = S⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = S⁻¹ * (S * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ)) := by rw [hcheck]
      _ = (S⁻¹ * S) * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ) := by
          rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by rw [hSL, Matrix.one_mul]
  have hquad_spec : ∀ w : I → ℝ,
      (∑ i, ((Uᵀ.mulVec w) i) ^ 2) = (∑ i, (w i) ^ 2) ∧
      quadFormMat S⁻¹ w = ∑ i, (lam i)⁻¹ * ((Uᵀ.mulVec w) i) ^ 2 := by
    intro w
    set z : I → ℝ := Uᵀ.mulVec w
    have hnorm_z : (∑ i, (z i) ^ 2) = ∑ i, (w i) ^ 2 := by
      have h1 : (∑ i, (z i) ^ 2) = dotProduct z z := by
        unfold dotProduct; refine Finset.sum_congr rfl fun i _ ↦ sq _
      have h2 : (∑ i, (w i) ^ 2) = dotProduct w w := by
        unfold dotProduct; refine Finset.sum_congr rfl fun i _ ↦ sq _
      rw [h1, h2]; dsimp [z]
      calc dotProduct (Uᵀ.mulVec w) (Uᵀ.mulVec w)
          = dotProduct w ((U * Uᵀ).mulVec w) := by
            unfold dotProduct Matrix.mulVec Matrix.transpose
            simp only [Matrix.of_apply, Matrix.mul_apply]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        _ = dotProduct w w := by rw [hUUt, Matrix.one_mulVec]
    refine ⟨hnorm_z, ?_⟩
    rw [quadFormMat_eq_dotProduct_mulVec, hSinv_diag]
    have hmulz : (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ).mulVec w =
        U.mulVec ((Matrix.diagonal (fun i ↦ (lam i)⁻¹)).mulVec z) := by
      dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmulz]
    calc dotProduct w (U.mulVec ((Matrix.diagonal (fun i ↦ (lam i)⁻¹)).mulVec z))
        = dotProduct z ((Matrix.diagonal (fun i ↦ (lam i)⁻¹)).mulVec z) := by
          dsimp [z]
          unfold dotProduct Matrix.mulVec Matrix.transpose
          simp only [Matrix.of_apply, Matrix.mul_apply]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ i, (lam i)⁻¹ * (z i) ^ 2 := by
          unfold dotProduct Matrix.mulVec
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          unfold dotProduct
          rw [Finset.sum_eq_single i]
          · simp [sq]; ring
          · intro j _ hji; rw [Matrix.diagonal_apply_ne _ (Ne.symm hji), zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨hdet_pos, hSR, hSL, inv_pos.mpr hchi_pos, inv_anti₀ hS.hlo_pos hS.hle, hinv_symm,
    fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [(hquad_spec w).2, ← (hquad_spec w).1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpos : 0 < lam i := lt_of_lt_of_le hS.hlo_pos (hlam_bounds i).1
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos (hlam_bounds i).2) (sq_nonneg _)
  · rw [(hquad_spec w).2, ← (hquad_spec w).1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hS.hlo_pos (hlam_bounds i).1) (sq_nonneg _)

/-- Scaling off-block covariance entries between `U` and `Uᶜ` by `t ∈ [0, 1]` preserves
    `CovBand c_lo c_hi` uniformly at every parameter `t`. -/
theorem covBand_scaleCross [DecidableEq I] {c_lo c_hi : ℝ} (U : Finset I) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S) :
    CovBand c_lo c_hi (scaleCross U t S) := by
  have hsymm : (scaleCross U t S).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, scaleCross, isSymm_apply hS.hsymm j i]
    by_cases hij : (i ∈ U ↔ j ∈ U)
    · have hji : (j ∈ U ↔ i ∈ U) := hij.symm
      rw [if_pos hij, if_pos hji]
    · have hji : ¬ (j ∈ U ↔ i ∈ U) := fun h ↦ hij h.symm
      rw [if_neg hij, if_neg hji]
  have hq0_bounds : ∀ v : I → ℝ,
      c_lo * (∑ i, (v i) ^ 2) ≤ quadFormMat (scaleCross U 0 S) v ∧
      quadFormMat (scaleCross U 0 S) v ≤ c_hi * (∑ i, (v i) ^ 2) := by
    intro v
    let vU : I → ℝ := maskTo U v
    let vUc : I → ℝ := maskTo Uᶜ v
    have hsplit_q : quadFormMat (scaleCross U 0 S) v =
        quadFormMat S vU + quadFormMat S vUc :=
      quadFormMat_scaleCross_zero U S v
    have hsplit_norm : (∑ i, (v i) ^ 2) = (∑ i, (vU i) ^ 2) + ∑ i, (vUc i) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [vU, vUc, maskTo]
      by_cases hi : i ∈ U <;> simp [hi]
    rw [hsplit_q, hsplit_norm, mul_add, mul_add]
    exact ⟨add_le_add (hS.hlower vU) (hS.hlower vUc),
      add_le_add (hS.hupper vU) (hS.hupper vUc)⟩
  refine ⟨hS.hlo_pos, hS.hle, hsymm, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [quadFormMat_scaleCross]
    have h0 := (hq0_bounds v).1
    have h1 := hS.hlower v
    nlinarith
  · rw [quadFormMat_scaleCross]
    have h0 := (hq0_bounds v).2
    have h1 := hS.hupper v
    nlinarith

/-- Covariance matrix restricted to `U` with `c_lo` on the decoupled complement diagonal:
    preserves `CovBand c_lo c_hi` for all `0 < c_lo ≤ c_hi`. -/
def covPinch [DecidableEq I] (c_lo : ℝ) (U : Finset I) (S : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦
    if i ∈ U ∧ j ∈ U then S i j else if i = j then c_lo else 0

theorem quadFormMat_covPinch [DecidableEq I] (c_lo : ℝ) (U : Finset I) (S : Matrix I I ℝ)
    (v : I → ℝ) :
    quadFormMat (covPinch c_lo U S) v =
      quadFormMat S (maskTo U v) + c_lo * ∑ i ∈ Uᶜ, (v i) ^ 2 := by
  unfold quadFormMat covPinch maskTo
  have h1 : (∑ i, ∑ j,
      (if i ∈ U then v i else 0) * S i j * (if j ∈ U then v j else 0)) =
      ∑ i ∈ U, ∑ j ∈ U, v i * S i j * v j := by
    rw [← Finset.sum_add_sum_compl U]
    have hout : ∑ i ∈ Uᶜ, ∑ j,
        (if i ∈ U then v i else 0) * S i j * (if j ∈ U then v j else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [if_neg (Finset.mem_compl.mp hi), zero_mul, zero_mul]
    rw [hout, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [if_pos hi, ← Finset.sum_add_sum_compl U]
    have hout2 : ∑ j ∈ Uᶜ, v i * S i j * (if j ∈ U then v j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [if_neg (Finset.mem_compl.mp hj), mul_zero]
    rw [hout2, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ by rw [if_pos hj]
  rw [h1, ← Finset.sum_add_sum_compl U]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_add_sum_compl U]
    have hout : ∑ j ∈ Uᶜ,
        v i * (if i ∈ U ∧ j ∈ U then S i j else if i = j then c_lo else 0) * v j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjU : j ∉ U := Finset.mem_compl.mp hj
      have hne : i ≠ j := fun h ↦ hjU (h ▸ hi)
      simp [hi, hjU, hne]
    rw [hout, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ by simp [hi, hj]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiU : i ∉ U := Finset.mem_compl.mp hi
    rw [Finset.sum_eq_single i]
    · simp [hiU]; ring
    · intro j _ hji; simp [hiU, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem covBand_covPinch [DecidableEq I] {c_lo c_hi : ℝ} (U : Finset I) {S : Matrix I I ℝ}
    (hS : CovBand c_lo c_hi S) :
    CovBand c_lo c_hi (covPinch c_lo U S) := by
  have hsymm : (covPinch c_lo U S).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, covPinch, Matrix.of_apply, isSymm_apply hS.hsymm j i]
    by_cases h : j ∈ U ∧ i ∈ U
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
    · have h' : ¬ (i ∈ U ∧ j ∈ U) := fun hh ↦ h ⟨hh.2, hh.1⟩
      rw [if_neg h, if_neg h']
      by_cases hij : j = i
      · subst hij; simp
      · have hji : i ≠ j := fun hh ↦ hij hh.symm
        simp [hij, hji]
  have hnorm : ∀ v : I → ℝ,
      (∑ i, ((maskTo U v) i) ^ 2) + (∑ i ∈ Uᶜ, (v i) ^ 2) = ∑ i, (v i) ^ 2 := by
    intro v
    have h1 : (∑ i, ((maskTo U v) i) ^ 2) = ∑ i ∈ U, (v i) ^ 2 := by
      rw [← Finset.sum_add_sum_compl U]
      have hz : ∑ i ∈ Uᶜ, ((maskTo U v) i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [maskTo, Finset.mem_compl.mp hi]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ by simp [maskTo, hi]
    rw [h1, Finset.sum_add_sum_compl U]
  refine ⟨hS.hlo_pos, hS.hle, hsymm, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [quadFormMat_covPinch]
    have h1 := hS.hlower (maskTo U v)
    have hn := hnorm v
    nlinarith
  · rw [quadFormMat_covPinch]
    have h1 := hS.hupper (maskTo U v)
    have hn := hnorm v
    have hcompl_nn : 0 ≤ ∑ i ∈ Uᶜ, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith [hS.hle]

/-- Restricting a `CovBand c_lo c_hi` matrix to `{i // i ∈ U}` preserves `CovBand c_lo c_hi`. -/
theorem covBand_submatrix_in [DecidableEq I] {c_lo c_hi : ℝ} {S : Matrix I I ℝ}
    (hS : CovBand c_lo c_hi S) (U : Finset I) :
    CovBand c_lo c_hi (S.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1)) := by
  have hin : ∀ g : I → ℝ, ∑ i : {i // i ∈ U}, g i.1 = ∑ i ∈ U, g i := fun g ↦
    (Finset.sum_subtype U (fun _ ↦ Iff.rfl) g).symm
  let SU : Matrix {i // i ∈ U} {i // i ∈ U} ℝ := S.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  have hvec : ∀ x : {i // i ∈ U} → ℝ,
      let v : I → ℝ := fun k ↦ if hk : k ∈ U then x ⟨k, hk⟩ else 0
      (∑ k : I, (v k) ^ 2) = (∑ i, (x i) ^ 2) ∧ quadFormMat S v = quadFormMat SU x := by
    intro x v
    have hn : (∑ k : I, (v k) ^ 2) = ∑ i, (x i) ^ 2 := by
      rw [← Finset.sum_add_sum_compl U]
      have hz : ∑ k ∈ Uᶜ, (v k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [v, Finset.mem_compl.mp hk]
      rw [hz, add_zero, ← hin (fun k ↦ (v k) ^ 2)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v, i.2]
    have hq : quadFormMat S v = quadFormMat SU x := by
      unfold quadFormMat SU
      rw [← Finset.sum_add_sum_compl U]
      have hz1 : ∑ k ∈ Uᶜ, ∑ l, v k * S k l * v l = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l _ ↦ by
          simp [v, Finset.mem_compl.mp hk]
      rw [hz1, add_zero, ← hin (fun k ↦ ∑ l, v k * S k l * v l)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_sum_compl U]
      have hz2 : ∑ l ∈ Uᶜ, v i.1 * S i.1 l * v l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by simp [v, Finset.mem_compl.mp hl]
      rw [hz2, add_zero, ← hin (fun l ↦ v i.1 * S i.1 l * v l)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [v, i.2, j.2]
    exact ⟨hn, hq⟩
  refine ⟨hS.hlo_pos, hS.hle, Matrix.ext fun i j ↦ isSymm_apply hS.hsymm j.1 i.1,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hn, hq⟩ := hvec x
    have h := hS.hlower (fun k ↦ if hk : k ∈ U then x ⟨k, hk⟩ else 0)
    rwa [hn, hq] at h
  · obtain ⟨hn, hq⟩ := hvec x
    have h := hS.hupper (fun k ↦ if hk : k ∈ U then x ⟨k, hk⟩ else 0)
    rwa [hn, hq] at h

/-- Restricting a `CovBand c_lo c_hi` matrix to `{i // i ∉ U}` preserves `CovBand c_lo c_hi`. -/
theorem covBand_submatrix_out [DecidableEq I] {c_lo c_hi : ℝ} {S : Matrix I I ℝ}
    (hS : CovBand c_lo c_hi S) (U : Finset I) :
    CovBand c_lo c_hi (S.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1)) := by
  have hout : ∀ g : I → ℝ, ∑ i : {i // i ∉ U}, g i.1 = ∑ i ∈ Uᶜ, g i := fun g ↦
    (Finset.sum_subtype Uᶜ (fun _ ↦ Finset.mem_compl) g).symm
  let SW : Matrix {i // i ∉ U} {i // i ∉ U} ℝ := S.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  have hvec : ∀ y : {i // i ∉ U} → ℝ,
      let v : I → ℝ := fun k ↦ if hk : k ∈ U then 0 else y ⟨k, hk⟩
      (∑ k : I, (v k) ^ 2) = (∑ i, (y i) ^ 2) ∧ quadFormMat S v = quadFormMat SW y := by
    intro y v
    have hn : (∑ k : I, (v k) ^ 2) = ∑ i, (y i) ^ 2 := by
      rw [← Finset.sum_add_sum_compl U]
      have hz : ∑ k ∈ U, (v k) ^ 2 = 0 := Finset.sum_eq_zero fun k hk ↦ by simp [v, hk]
      rw [hz, zero_add, ← hout (fun k ↦ (v k) ^ 2)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v, i.2]
    have hq : quadFormMat S v = quadFormMat SW y := by
      unfold quadFormMat SW
      rw [← Finset.sum_add_sum_compl U]
      have hz1 : ∑ k ∈ U, ∑ l, v k * S k l * v l = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l _ ↦ by simp [v, hk]
      rw [hz1, zero_add, ← hout (fun k ↦ ∑ l, v k * S k l * v l)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_sum_compl U]
      have hz2 : ∑ l ∈ U, v i.1 * S i.1 l * v l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by simp [v, hl]
      rw [hz2, zero_add, ← hout (fun l ↦ v i.1 * S i.1 l * v l)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [v, i.2, j.2]
    exact ⟨hn, hq⟩
  refine ⟨hS.hlo_pos, hS.hle, Matrix.ext fun i j ↦ isSymm_apply hS.hsymm j.1 i.1,
    fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨hn, hq⟩ := hvec y
    have h := hS.hlower (fun k ↦ if hk : k ∈ U then 0 else y ⟨k, hk⟩)
    rwa [hn, hq] at h
  · obtain ⟨hn, hq⟩ := hvec y
    have h := hS.hupper (fun k ↦ if hk : k ∈ U then 0 else y ⟨k, hk⟩)
    rwa [hn, hq] at h

/-- **Block-diagonal inverse preservation:** if `S ∈ CovBand c_lo c_hi` has zero cross-entries
    between `U` and `Uᶜ`, then `S⁻¹` also has zero cross-entries between `U` and `Uᶜ`, and its
    two diagonal blocks equal `(S_{UU})⁻¹` and `(S_{Uᶜ Uᶜ})⁻¹`. -/
theorem inv_block_eq_zero_cross [DecidableEq I] {c_lo c_hi : ℝ} {S : Matrix I I ℝ}
    (hS : CovBand c_lo c_hi S) (U : Finset I)
    (hblock : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → S i j = 0) :
    (∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → S⁻¹ i j = 0) ∧
    S⁻¹.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1) =
      (S.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1))⁻¹ ∧
    S⁻¹.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1) =
      (S.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1))⁻¹ := by
  have hin : ∀ g : I → ℝ, ∑ i : {i // i ∈ U}, g i.1 = ∑ i ∈ U, g i := fun g ↦
    (Finset.sum_subtype U (fun _ ↦ Iff.rfl) g).symm
  have hout : ∀ g : I → ℝ, ∑ i : {i // i ∉ U}, g i.1 = ∑ i ∈ Uᶜ, g i := fun g ↦
    (Finset.sum_subtype Uᶜ (fun _ ↦ Finset.mem_compl) g).symm
  let SU : Matrix {i // i ∈ U} {i // i ∈ U} ℝ := S.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  let SW : Matrix {i // i ∉ U} {i // i ∉ U} ℝ := S.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  obtain ⟨_, hSUR, _, _⟩ := covBand_inv (covBand_submatrix_in hS U)
  obtain ⟨_, hSWR, _, _⟩ := covBand_inv (covBand_submatrix_out hS U)
  obtain ⟨_, _, hSL, _⟩ := covBand_inv hS
  let M : Matrix I I ℝ := Matrix.of fun i j ↦
    if hi : i ∈ U then
      if hj : j ∈ U then SU⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if hj : j ∈ U then 0 else SW⁻¹ ⟨i, hi⟩ ⟨j, hj⟩
  have hSM : S * M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    rw [← Finset.sum_add_sum_compl U]
    by_cases hi : i ∈ U
    · by_cases hj : j ∈ U
      · have h0 : ∑ k ∈ Uᶜ, S i k * M k j = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [M, Finset.mem_compl.mp hk, hj]
        rw [h0, add_zero, ← hin (fun k ↦ S i k * M k j)]
        have hsub : (∑ k : {k // k ∈ U}, S i k.1 * M k.1 j) = (SU * SU⁻¹) ⟨i, hi⟩ ⟨j, hj⟩ := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [M, k.2, hj, SU]
        rw [hsub, hSUR, Matrix.one_apply]
        simp [Subtype.ext_iff]
      · have h1 : ∑ k ∈ U, S i k * M k j = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [M, hk, hj]
        have h2 : ∑ k ∈ Uᶜ, S i k * M k j = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [hblock i k (Or.inl ⟨hi, Finset.mem_compl.mp hk⟩), zero_mul]
        have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
        rw [h1, h2, add_zero, if_neg hne]
    · by_cases hj : j ∈ U
      · have h1 : ∑ k ∈ U, S i k * M k j = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [hblock i k (Or.inr ⟨hi, hk⟩), zero_mul]
        have h2 : ∑ k ∈ Uᶜ, S i k * M k j = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [M, Finset.mem_compl.mp hk, hj]
        have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
        rw [h1, h2, add_zero, if_neg hne]
      · have h1 : ∑ k ∈ U, S i k * M k j = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [M, hk, hj]
        rw [h1, zero_add, ← hout (fun k ↦ S i k * M k j)]
        have hsub : (∑ k : {k // k ∉ U}, S i k.1 * M k.1 j) = (SW * SW⁻¹) ⟨i, hi⟩ ⟨j, hj⟩ := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [M, k.2, hj, SW]
        rw [hsub, hSWR, Matrix.one_apply]
        simp [Subtype.ext_iff]
  have hSinv_eq : S⁻¹ = M := by
    calc S⁻¹ = S⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = S⁻¹ * (S * M) := by rw [hSM]
      _ = (S⁻¹ * S) * M := by rw [Matrix.mul_assoc]
      _ = M := by rw [hSL, Matrix.one_mul]
  rw [hSinv_eq]
  refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩
  · rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> simp [M, hi, hj]
  · ext i j; simp [M, i.2, j.2, SU]
  · ext i j; simp [M, i.2, j.2, SW]

end CovarianceBand

/-! ## Section 2. Normalized covariance expectation and exact Schur marginalization -/

section CovarianceExpectation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- 1-loop Gaussian determinant normalizer `∫ exp (-(1/2) vᵀ S⁻¹ v) dv` of a covariance `S`. -/
def covNorm (S : Matrix I I ℝ) : ℝ :=
  ∫ v : I → ℝ, Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)

/-- Normalized Gaussian expectation with covariance `S`:
    `covExpect S Φ = (∫ Φ(v) exp (-(1/2) vᵀ S⁻¹ v) dv) / covNorm S`. -/
def covExpect (S : Matrix I I ℝ) (Φ : (I → ℝ) → ℝ) : ℝ :=
  (∫ v : I → ℝ, Φ v * Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)) / covNorm S

theorem covNorm_pos {c_lo c_hi : ℝ} {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S) :
    0 < covNorm S := by
  obtain ⟨_, _, _, hinv⟩ := covBand_inv hS
  obtain ⟨hdet, _, heq⟩ :=
    gaussian_multidim_integral_eq_det S⁻¹ (isHermitian_of_isSymm hinv.hsymm)
      hinv.hlo_pos hinv.hlower
  change 0 < multidimGaussZ S⁻¹
  rw [heq]
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (pow_pos h2pi _) (Real.sqrt_pos.mpr hdet)

/-- Lower bound on `covNorm S` across `CovBand c_lo c_hi`. -/
theorem covNorm_ge_diag {c_lo c_hi : ℝ} {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S) :
    (∫ v : I → ℝ, Real.exp (-(1 / 2) * (c_lo⁻¹ * ∑ i, (v i) ^ 2))) ≤ covNorm S := by
  obtain ⟨_, _, _, hK⟩ := covBand_inv hS
  obtain ⟨_, hint, _⟩ :=
    gaussian_multidim_integral_eq_det S⁻¹ (isHermitian_of_isSymm hK.hsymm) hK.hlo_pos hK.hlower
  unfold covNorm
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    hint (Filter.Eventually.of_forall fun v ↦ ?_)
  exact Real.exp_le_exp.mpr (by linarith [hK.hupper v])

/-- Exact separation of the 1-loop determinant normalizer from the massive covariance integral:
    for precision matrix `H` (`CovBand c_lo c_hi H`, covariance `S = H⁻¹`),
    `∫ Φ(v) exp (-(1/2) vᵀ H v) dv = covNorm (H⁻¹) * covExpect (H⁻¹) Φ`. -/
theorem integral_gauss_eq_covNorm_mul_covExpect {c_lo c_hi : ℝ} {H : Matrix I I ℝ}
    (hH : CovBand c_lo c_hi H) (Φ : (I → ℝ) → ℝ) :
    (∫ v : I → ℝ, Φ v * Real.exp (-(1 / 2) * quadFormMat H v)) =
      covNorm H⁻¹ * covExpect H⁻¹ Φ := by
  obtain ⟨_, _, hHL, hHinv⟩ := covBand_inv hH
  have hinv_inv : (H⁻¹)⁻¹ = H := by
    obtain ⟨_, _, hHinvL, _⟩ := covBand_inv hHinv
    calc (H⁻¹)⁻¹ = (H⁻¹)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (H⁻¹)⁻¹ * (H⁻¹ * H) := by rw [hHL]
      _ = ((H⁻¹)⁻¹ * H⁻¹) * H := by rw [Matrix.mul_assoc]
      _ = H := by rw [hHinvL, Matrix.one_mul]
  unfold covExpect covNorm
  rw [hinv_inv]
  have hpos : 0 < ∫ v : I → ℝ, Real.exp (-(1 / 2) * quadFormMat H v) := by
    have h := covNorm_pos hHinv
    unfold covNorm at h
    rwa [hinv_inv] at h
  exact (mul_div_cancel₀ _ hpos.ne').symm

theorem covExpect_const {c_lo c_hi : ℝ} {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S) (a : ℝ) :
    covExpect S (fun _ ↦ a) = a := by
  unfold covExpect covNorm
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ a (covNorm_pos hS).ne'

/-- Factorization of `covExpect` across a decoupled block split `(U, Uᶜ)`. -/
theorem covExpect_block_split {c_lo c_hi : ℝ} {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S)
    (U : Finset I) (hblock : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → S i j = 0)
    {Φ Ψ : (I → ℝ) → ℝ} (hΦ : DepOn Φ U) (hΨ : DepOn Ψ Uᶜ) :
    covExpect S (fun v ↦ Φ v * Ψ v) = covExpect S Φ * covExpect S Ψ := by
  obtain ⟨hinv_blk, _, _⟩ := inv_block_eq_zero_cross hS U hblock
  let extIn : ({i // i ∈ U} → ℝ) → (I → ℝ) := fun x k ↦ if hk : k ∈ U then x ⟨k, hk⟩ else 0
  let extOut : ({i // i ∉ U} → ℝ) → (I → ℝ) := fun y k ↦ if hk : k ∈ U then 0 else y ⟨k, hk⟩
  let Φ₁ : ({i // i ∈ U} → ℝ) → ℝ := fun x ↦ Φ (extIn x)
  let Ψ₂ : ({i // i ∉ U} → ℝ) → ℝ := fun y ↦ Ψ (extOut y)
  have hΦ_eq : ∀ v : I → ℝ, Φ v = Φ₁ (restrictIn U v) := fun v ↦
    hΦ v (extIn (restrictIn U v)) fun i hi ↦ by simp [extIn, restrictIn, hi]
  have hΨ_eq : ∀ v : I → ℝ, Ψ v = Ψ₂ (restrictOut U v) := fun v ↦
    hΨ v (extOut (restrictOut U v)) fun i hi ↦ by
      have hiU : i ∉ U := Finset.mem_compl.mp hi
      simp [extOut, restrictOut, hiU]
  have hnum_both : (∫ v : I → ℝ, (Φ v * Ψ v) * Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)) =
      (∫ x : {i // i ∈ U} → ℝ, Φ₁ x * Real.exp (-(1 / 2) *
        quadFormMat (S⁻¹.submatrix (fun i ↦ i.1) (fun i ↦ i.1)) x)) *
      (∫ y : {i // i ∉ U} → ℝ, Ψ₂ y * Real.exp (-(1 / 2) *
        quadFormMat (S⁻¹.submatrix (fun i ↦ i.1) (fun i ↦ i.1)) y)) := by
    have hcongr : (fun v : I → ℝ ↦ (Φ v * Ψ v) * Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)) =
        fun v ↦ Φ₁ (restrictIn U v) * Ψ₂ (restrictOut U v) *
          Real.exp (-(1 / 2) * quadFormMat S⁻¹ v) := by
      funext v; rw [hΦ_eq v, hΨ_eq v]
    rw [hcongr]
    exact integral_gaussWeight_of_block S⁻¹ U hinv_blk Φ₁ Ψ₂
  have hnum_Φ : (∫ v : I → ℝ, Φ v * Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)) =
      (∫ x : {i // i ∈ U} → ℝ, Φ₁ x * Real.exp (-(1 / 2) *
        quadFormMat (S⁻¹.submatrix (fun i ↦ i.1) (fun i ↦ i.1)) x)) *
      (∫ y : {i // i ∉ U} → ℝ, 1 * Real.exp (-(1 / 2) *
        quadFormMat (S⁻¹.submatrix (fun i ↦ i.1) (fun i ↦ i.1)) y)) := by
    have hcongr : (fun v : I → ℝ ↦ Φ v * Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)) =
        fun v ↦ Φ₁ (restrictIn U v) * (fun _ ↦ (1 : ℝ)) (restrictOut U v) *
          Real.exp (-(1 / 2) * quadFormMat S⁻¹ v) := by
      funext v; rw [hΦ_eq v, mul_one]
    rw [hcongr]
    exact integral_gaussWeight_of_block S⁻¹ U hinv_blk Φ₁ (fun _ ↦ 1)
  have hnum_Ψ : (∫ v : I → ℝ, Ψ v * Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)) =
      (∫ x : {i // i ∈ U} → ℝ, 1 * Real.exp (-(1 / 2) *
        quadFormMat (S⁻¹.submatrix (fun i ↦ i.1) (fun i ↦ i.1)) x)) *
      (∫ y : {i // i ∉ U} → ℝ, Ψ₂ y * Real.exp (-(1 / 2) *
        quadFormMat (S⁻¹.submatrix (fun i ↦ i.1) (fun i ↦ i.1)) y)) := by
    have hcongr : (fun v : I → ℝ ↦ Ψ v * Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)) =
        fun v ↦ (fun _ ↦ (1 : ℝ)) (restrictIn U v) * Ψ₂ (restrictOut U v) *
          Real.exp (-(1 / 2) * quadFormMat S⁻¹ v) := by
      funext v; rw [hΨ_eq v, one_mul]
    rw [hcongr]
    exact integral_gaussWeight_of_block S⁻¹ U hinv_blk (fun _ ↦ 1) Ψ₂
  have hden : covNorm S =
      (∫ x : {i // i ∈ U} → ℝ, 1 * Real.exp (-(1 / 2) *
        quadFormMat (S⁻¹.submatrix (fun i ↦ i.1) (fun i ↦ i.1)) x)) *
      (∫ y : {i // i ∉ U} → ℝ, 1 * Real.exp (-(1 / 2) *
        quadFormMat (S⁻¹.submatrix (fun i ↦ i.1) (fun i ↦ i.1)) y)) := by
    unfold covNorm
    have hcongr : (fun v : I → ℝ ↦ Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)) =
        fun v ↦ (fun _ ↦ (1 : ℝ)) (restrictIn U v) * (fun _ ↦ (1 : ℝ)) (restrictOut U v) *
          Real.exp (-(1 / 2) * quadFormMat S⁻¹ v) := by
      funext v; simp
    rw [hcongr]
    exact integral_gaussWeight_of_block S⁻¹ U hinv_blk (fun _ ↦ 1) (fun _ ↦ 1)
  have hden_ne : covNorm S ≠ 0 := (covNorm_pos hS).ne'
  rw [hden] at hden_ne
  unfold covExpect
  rw [hnum_both, hnum_Φ, hnum_Ψ, hden]
  field_simp [(mul_ne_zero_iff.mp hden_ne).1, (mul_ne_zero_iff.mp hden_ne).2]

/-- **Exact Schur-Complement Gaussian Marginalization (`covExpect_marginal_eq`):**
    For any `S ∈ CovBand c_lo c_hi` and any `Φ` depending only on `U` (`DepOn Φ U`),
    `covExpect S Φ = covExpect (S.submatrix Subtype.val Subtype.val) (Φ ∘ extIn)`. -/
theorem covExpect_marginal_eq {c_lo c_hi : ℝ} {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S)
    (U : Finset I) {Φ : (I → ℝ) → ℝ} (hΦ : DepOn Φ U) :
    covExpect S Φ =
      covExpect (S.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1))
        (fun x : {i // i ∈ U} → ℝ ↦ Φ (fun k ↦ if hk : k ∈ U then x ⟨k, hk⟩ else 0)) := by
  have hin : ∀ g : I → ℝ, ∑ i : {i // i ∈ U}, g i.1 = ∑ i ∈ U, g i := fun g ↦
    (Finset.sum_subtype U (fun _ ↦ Iff.rfl) g).symm
  have hout : ∀ g : I → ℝ, ∑ i : {i // i ∉ U}, g i.1 = ∑ i ∈ Uᶜ, g i := fun g ↦
    (Finset.sum_subtype Uᶜ (fun _ ↦ Finset.mem_compl) g).symm
  obtain ⟨_, hSR, _, hK⟩ := covBand_inv hS
  set K : Matrix I I ℝ := S⁻¹
  let SU : Matrix {i // i ∈ U} {i // i ∈ U} ℝ := S.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  let KUU : Matrix {i // i ∈ U} {i // i ∈ U} ℝ := K.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  let KUW : Matrix {i // i ∈ U} {i // i ∉ U} ℝ := K.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  let KWU : Matrix {i // i ∉ U} {i // i ∈ U} ℝ := K.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  let KWW : Matrix {i // i ∉ U} {i // i ∉ U} ℝ := K.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  have hSU_band : CovBand c_lo c_hi SU := covBand_submatrix_in hS U
  have hKWW_band : CovBand c_hi⁻¹ c_lo⁻¹ KWW := covBand_submatrix_out hK U
  obtain ⟨_, hKWWR, hKWWL, hKWW_inv⟩ := covBand_inv hKWW_band
  obtain ⟨_, _, hSUL, _⟩ := covBand_inv hSU_band
  let SUW : Matrix {i // i ∈ U} {i // i ∉ U} ℝ := S.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  have hblock_12 : SU * KUW + SUW * KWW = 0 := by
    ext i j
    have h0 : (S * K) i.1 j.1 = 0 := by
      rw [hSR, Matrix.one_apply]
      have hne : i.1 ≠ j.1 := fun h ↦ j.2 (h ▸ i.2)
      exact if_neg hne
    rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl U,
      ← hin (fun k ↦ S i.1 k * K k j.1), ← hout (fun k ↦ S i.1 k * K k j.1)] at h0
    simpa [Matrix.add_apply, Matrix.mul_apply, SU, SUW, KUW, KWW] using h0
  have hblock_11 : SU * KUU + SUW * KWU = 1 := by
    ext i j
    have h1 : (S * K) i.1 j.1 = (1 : Matrix I I ℝ) i.1 j.1 := by rw [hSR]
    rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl U,
      ← hin (fun k ↦ S i.1 k * K k j.1), ← hout (fun k ↦ S i.1 k * K k j.1)] at h1
    have h1' : (1 : Matrix I I ℝ) i.1 j.1 =
        (1 : Matrix {i // i ∈ U} {i // i ∈ U} ℝ) i j := by
      simp [Matrix.one_apply, Subtype.ext_iff]
    rw [h1'] at h1
    simpa [Matrix.add_apply, Matrix.mul_apply, SU, SUW, KUU, KWU] using h1
  have hSUW_eq : SUW = -(SU * KUW * KWW⁻¹) := by
    have h1 : SUW * KWW = -(SU * KUW) := eq_neg_of_add_eq_zero_right hblock_12
    calc SUW = SUW * (KWW * KWW⁻¹) := by rw [hKWWR, Matrix.mul_one]
      _ = (SUW * KWW) * KWW⁻¹ := by rw [Matrix.mul_assoc]
      _ = -(SU * KUW * KWW⁻¹) := by rw [h1, Matrix.neg_mul]
  have hSchur_eq : KUU - KUW * KWW⁻¹ * KWU = SU⁻¹ := by
    have h1 : SU * (KUU - KUW * KWW⁻¹ * KWU) = 1 := by
      rw [Matrix.mul_sub, sub_eq_add_neg]
      have h2 : -(SU * (KUW * KWW⁻¹ * KWU)) = SUW * KWU := by
        rw [hSUW_eq, Matrix.neg_mul, neg_neg]
        simp only [Matrix.mul_assoc]
      rw [h2]
      exact hblock_11
    calc KUU - KUW * KWW⁻¹ * KWU
        = (SU⁻¹ * SU) * (KUU - KUW * KWW⁻¹ * KWU) := by rw [hSUL, Matrix.one_mul]
      _ = SU⁻¹ * (SU * (KUU - KUW * KWW⁻¹ * KWU)) := by rw [Matrix.mul_assoc]
      _ = SU⁻¹ := by rw [h1, Matrix.mul_one]
  have hquad_schur : ∀ v : I → ℝ,
      let x := restrictIn U v
      let y := restrictOut U v
      quadFormMat K v =
        quadFormMat SU⁻¹ x + quadFormMat KWW (y + (KWW⁻¹ * KWU).mulVec x) := by
    intro v x y
    have hKUW_T : KUWᵀ = KWU := Matrix.ext fun i j ↦ isSymm_apply hK.hsymm j.1 i.1
    have hK_split : quadFormMat K v =
        quadFormMat KUU x + 2 * dotProduct x (KUW.mulVec y) + quadFormMat KWW y := by
      unfold quadFormMat
      have hU : (∑ i ∈ U, ∑ j, v i * K i j * v j) =
          quadFormMat KUU x + dotProduct x (KUW.mulVec y) := by
        unfold quadFormMat dotProduct Matrix.mulVec
        rw [← hin (fun i ↦ ∑ j, v i * K i j * v j), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_sum_compl U, ← hin (fun j ↦ v i.1 * K i.1 j * v j),
          ← hout (fun j ↦ v i.1 * K i.1 j * v j)]
        congr 1
        unfold dotProduct
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [x, y, restrictIn, restrictOut, KUW]
        ring
      have hW : (∑ i ∈ Uᶜ, ∑ j, v i * K i j * v j) =
          dotProduct x (KUW.mulVec y) + quadFormMat KWW y := by
        unfold quadFormMat
        rw [← hout (fun i ↦ ∑ j, v i * K i j * v j)]
        have hcross : (∑ i : {i // i ∉ U}, ∑ j : {j // j ∈ U}, v i.1 * K i.1 j.1 * v j.1) =
            dotProduct x (KUW.mulVec y) := by
          rw [Finset.sum_comm]
          unfold dotProduct Matrix.mulVec
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          unfold dotProduct
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [x, y, restrictIn, restrictOut, KUW]
          rw [isSymm_apply hK.hsymm i.1 j.1]
          ring
        rw [← hcross, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_sum_compl U, ← hin (fun j ↦ v i.1 * K i.1 j * v j),
          ← hout (fun j ↦ v i.1 * K i.1 j * v j)]
        rfl
      rw [← Finset.sum_add_sum_compl U (fun i ↦ ∑ j, v i * K i j * v j), hU, hW]
      ring
    rw [hK_split, ← hSchur_eq]
    set A := KWW⁻¹ * KWU
    have hKA : KWW * A = KWU := by dsimp [A]; rw [← Matrix.mul_assoc, hKWWR, Matrix.one_mul]
    have hAtK : Aᵀ * KWW = KUW := by
      dsimp [A]
      rw [Matrix.transpose_mul, hKWW_inv.hsymm.eq, ← hKUW_T, Matrix.mul_assoc, hKWWL,
        Matrix.mul_one]
    have hq_add : quadFormMat KWW (y + A.mulVec x) =
        quadFormMat KWW y + 2 * dotProduct x (KUW.mulVec y) +
          quadFormMat (KUW * KWW⁻¹ * KWU) x := by
      rw [quadFormMat_eq_dotProduct_mulVec, quadFormMat_eq_dotProduct_mulVec KWW y,
        quadFormMat_eq_dotProduct_mulVec (KUW * KWW⁻¹ * KWU) x]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        Matrix.mulVec_mulVec, hKA]
      have h1 : dotProduct y (KWU.mulVec x) = dotProduct x (KUW.mulVec y) := by
        rw [← hKUW_T]
        unfold dotProduct Matrix.mulVec Matrix.transpose
        simp only [Matrix.of_apply]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : dotProduct (A.mulVec x) (KWW.mulVec y) = dotProduct x (KUW.mulVec y) := by
        calc dotProduct (A.mulVec x) (KWW.mulVec y)
            = dotProduct x ((Aᵀ * KWW).mulVec y) := by
              unfold dotProduct Matrix.mulVec Matrix.transpose
              simp only [Matrix.of_apply, Matrix.mul_apply]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          _ = dotProduct x (KUW.mulVec y) := by rw [hAtK]
      have h3 : dotProduct (A.mulVec x) (KWU.mulVec x) =
          dotProduct x ((KUW * KWW⁻¹ * KWU).mulVec x) := by
        have hAt : Aᵀ = KUW * KWW⁻¹ := by
          dsimp [A]; rw [Matrix.transpose_mul, hKWW_inv.hsymm.eq, ← hKUW_T]
        calc dotProduct (A.mulVec x) (KWU.mulVec x)
            = dotProduct x ((Aᵀ * KWU).mulVec x) := by
              unfold dotProduct Matrix.mulVec Matrix.transpose
              simp only [Matrix.of_apply, Matrix.mul_apply]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          _ = dotProduct x ((KUW * KWW⁻¹ * KWU).mulVec x) := by rw [hAt, Matrix.mul_assoc]
      rw [h1, h2, h3]
      ring
    have hq_sub : quadFormMat (KUU - KUW * KWW⁻¹ * KWU) x =
        quadFormMat KUU x - quadFormMat (KUW * KWW⁻¹ * KWU) x := by
      unfold quadFormMat
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.sub_apply]
      ring
    rw [hq_sub, hq_add]
    ring
  let Φ₁ : ({i // i ∈ U} → ℝ) → ℝ :=
    fun x ↦ Φ (fun k ↦ if hk : k ∈ U then x ⟨k, hk⟩ else 0)
  have hΦ_eq : ∀ v : I → ℝ, Φ v = Φ₁ (restrictIn U v) := fun v ↦
    hΦ v _ fun k hk ↦ by simp [restrictIn, hk]
  have hfub : ∀ Ψ : (I → ℝ) → ℝ,
      (∀ v, Ψ v = (fun x ↦ Ψ (fun k ↦ if hk : k ∈ U then x ⟨k, hk⟩ else 0)) (restrictIn U v)) →
      (∫ v : I → ℝ, Ψ v * Real.exp (-(1 / 2) * quadFormMat K v)) =
        (∫ x : {i // i ∈ U} → ℝ,
          Ψ (fun k ↦ if hk : k ∈ U then x ⟨k, hk⟩ else 0) *
            Real.exp (-(1 / 2) * quadFormMat SU⁻¹ x)) *
        (∫ y : {i // i ∉ U} → ℝ, Real.exp (-(1 / 2) * quadFormMat KWW y)) := by
    intro Ψ hΨ
    let Ψ₁ : ({i // i ∈ U} → ℝ) → ℝ :=
      fun x ↦ Ψ (fun k ↦ if hk : k ∈ U then x ⟨k, hk⟩ else 0)
    have hmp := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : I ↦ ℝ)
      (fun i ↦ i ∈ U)
    have hpt : ∀ v : I → ℝ, Ψ v * Real.exp (-(1 / 2) * quadFormMat K v) =
        (fun z : ({i // i ∈ U} → ℝ) × ({i // i ∉ U} → ℝ) ↦
          (Ψ₁ z.1 * Real.exp (-(1 / 2) * quadFormMat SU⁻¹ z.1)) *
            Real.exp (-(1 / 2) * quadFormMat KWW (z.2 + (KWW⁻¹ * KWU).mulVec z.1)))
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) (fun i ↦ i ∈ U) v) := by
      intro v
      rw [hΨ v, hquad_schur v, mul_add, Real.exp_add]
      change _ =
        (Ψ₁ (restrictIn U v) * Real.exp (-(1 / 2) * quadFormMat SU⁻¹ (restrictIn U v))) *
        Real.exp (-(1 / 2) *
          quadFormMat KWW (restrictOut U v + (KWW⁻¹ * KWU).mulVec (restrictIn U v)))
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      hmp.integral_comp', MeasureTheory.Measure.volume_eq_prod]
    by_cases hint : Integrable
        (fun z : ({i // i ∈ U} → ℝ) × ({i // i ∉ U} → ℝ) ↦
          (Ψ₁ z.1 * Real.exp (-(1 / 2) * quadFormMat SU⁻¹ z.1)) *
            Real.exp (-(1 / 2) * quadFormMat KWW (z.2 + (KWW⁻¹ * KWU).mulVec z.1)))
        ((volume : Measure ({i // i ∈ U} → ℝ)).prod (volume : Measure ({i // i ∉ U} → ℝ)))
    · rw [MeasureTheory.integral_prod _ hint]
      have hshift : ∀ x : {i // i ∈ U} → ℝ,
          (∫ y : {i // i ∉ U} → ℝ,
            Real.exp (-(1 / 2) * quadFormMat KWW (y + (KWW⁻¹ * KWU).mulVec x))) =
          ∫ y : {i // i ∉ U} → ℝ, Real.exp (-(1 / 2) * quadFormMat KWW y) := fun x ↦
        integral_add_right_eq_self
          (fun y : {i // i ∉ U} → ℝ ↦ Real.exp (-(1 / 2) * quadFormMat KWW y))
          ((KWW⁻¹ * KWU).mulVec x)
      simp_rw [integral_const_mul, hshift, integral_mul_const]
    · have hx_not_int : ¬ Integrable
          (fun x : {i // i ∈ U} → ℝ ↦ Ψ₁ x * Real.exp (-(1 / 2) * quadFormMat SU⁻¹ x))
          volume := by
        intro hx_int
        apply hint
        have hshear_mp : MeasurePreserving
            (fun p : ({i // i ∈ U} → ℝ) × ({i // i ∉ U} → ℝ) ↦
              (p.1, p.2 + (KWW⁻¹ * KWU).mulVec p.1))
            ((volume : Measure ({i // i ∈ U} → ℝ)).prod (volume : Measure ({i // i ∉ U} → ℝ)))
            ((volume : Measure ({i // i ∈ U} → ℝ)).prod
              (volume : Measure ({i // i ∉ U} → ℝ))) := by
          refine MeasureTheory.MeasurePreserving.SkewProduct
            (MeasureTheory.MeasurePreserving.id _)
            (measurable_snd.add (Continuous.measurable ?_))
            (Filter.Eventually.of_forall fun x ↦
              MeasureTheory.measurePreserving_add_right volume ((KWW⁻¹ * KWU).mulVec x))
          exact continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun i _ ↦
            continuous_const.mul ((continuous_apply i).comp continuous_fst)
        obtain ⟨_, hy_int, _⟩ :=
          gaussian_multidim_integral_eq_det KWW (isHermitian_of_isSymm hKWW_band.hsymm)
            hKWW_band.hlo_pos hKWW_band.hlower
        exact hshear_mp.integrable_comp_of_integrable (hx_int.mul_prod hy_int)
      rw [integral_undef hint, integral_undef hx_not_int, zero_mul]
  unfold covExpect covNorm
  have h1 := hfub Φ hΦ_eq
  have h2 : (∫ v : I → ℝ, Real.exp (-(1 / 2) * quadFormMat K v)) =
      (∫ x : {i // i ∈ U} → ℝ, Real.exp (-(1 / 2) * quadFormMat SU⁻¹ x)) *
      (∫ y : {i // i ∉ U} → ℝ, Real.exp (-(1 / 2) * quadFormMat KWW y)) := by
    simpa only [one_mul] using hfub (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
  have hZWW_pos : 0 < ∫ y : {i // i ∉ U} → ℝ, Real.exp (-(1 / 2) * quadFormMat KWW y) := by
    obtain ⟨hdetW, _, heqW⟩ :=
      gaussian_multidim_integral_eq_det KWW (isHermitian_of_isSymm hKWW_band.hsymm)
        hKWW_band.hlo_pos hKWW_band.hlower
    change 0 < multidimGaussZ KWW
    rw [heqW]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _) (Real.sqrt_pos.mpr hdetW)
  dsimp [K, SU] at h1 h2 ⊢
  rw [h1, h2, mul_div_mul_right _ _ hZWW_pos.ne']

/-- **Marginal congruence of `covExpect`:** if `S₁` and `S₂` agree on `U × U` and `DepOn Φ U`,
    then `covExpect S₁ Φ = covExpect S₂ Φ`. -/
theorem covExpect_congr_matrix {c_lo₁ c_hi₁ c_lo₂ c_hi₂ : ℝ} {S₁ S₂ : Matrix I I ℝ}
    (hS₁ : CovBand c_lo₁ c_hi₁ S₁) (hS₂ : CovBand c_lo₂ c_hi₂ S₂)
    (U : Finset I) {Φ : (I → ℝ) → ℝ} (hΦ : DepOn Φ U)
    (heq : ∀ i ∈ U, ∀ j ∈ U, S₁ i j = S₂ i j) :
    covExpect S₁ Φ = covExpect S₂ Φ := by
  rw [covExpect_marginal_eq hS₁ U hΦ, covExpect_marginal_eq hS₂ U hΦ]
  have hsub : S₁.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1) =
      S₂.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1) :=
    Matrix.ext fun i j ↦ heq i.1 i.2 j.1 j.2
  rw [hsub]

end CovarianceExpectation

/-! ## Section 3. Volume-free marginal exponential moment and block-polynomial bounds -/

section MarginalBounds

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Volume-free sub-Gaussian marginal MGF bound (`covExpect_exp_subquad_le`):**
    For any `S ∈ CovBand c_lo c_hi` and any subset `U ⊆ I`,
    `covExpect S (fun v ↦ exp ((1 / (4 c_hi)) * ∑ i ∈ U, (v i)²)) ≤ (√2)^|U|`,
    with zero dependence on `|I|` or `c_lo`. -/
theorem covExpect_exp_subquad_le {c_lo c_hi : ℝ} {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S)
    (U : Finset I) :
    covExpect S (fun v : I → ℝ ↦ Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ U, (v i) ^ 2)) ≤
      (Real.sqrt 2) ^ U.card := by
  have hin : ∀ g : I → ℝ, ∑ i : {i // i ∈ U}, g i.1 = ∑ i ∈ U, g i := fun g ↦
    (Finset.sum_subtype U (fun _ ↦ Iff.rfl) g).symm
  have hdep : DepOn (fun v : I → ℝ ↦ Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ U, (v i) ^ 2)) U := by
    intro v v' hvv'
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hvv' i hi]
  rw [covExpect_marginal_eq hS U hdep]
  let SU : Matrix {i // i ∈ U} {i // i ∈ U} ℝ := S.submatrix (fun i ↦ i.1) (fun i ↦ i.1)
  have hchi_pos : 0 < c_hi := lt_of_lt_of_le hS.hlo_pos hS.hle
  have hSU_band : CovBand c_lo c_hi SU := covBand_submatrix_in hS U
  obtain ⟨_, hSUR, _, hSUinv_band⟩ := covBand_inv hSU_band
  let MU : Matrix {i // i ∈ U} {i // i ∈ U} ℝ :=
    SU⁻¹ - Matrix.diagonal fun _ ↦ (1 / (2 * c_hi))
  have hMU_symm : MU.IsSymm := hSUinv_band.hsymm.sub (Matrix.isSymm_diagonal _)
  have hMU_coer : ∀ x : {i // i ∈ U} → ℝ,
      (1 / (2 * c_hi)) * (∑ i, (x i) ^ 2) ≤ quadFormMat MU x := by
    intro x
    have hq : quadFormMat MU x = quadFormMat SU⁻¹ x - (1 / (2 * c_hi)) * ∑ i, (x i) ^ 2 := by
      have h1 : quadFormMat
          (SU⁻¹ + (-1 : ℝ) • Matrix.diagonal fun _ : {i // i ∈ U} ↦ (1 / (2 * c_hi))) x =
          quadFormMat SU⁻¹ x +
            (-1 : ℝ) * quadFormMat (Matrix.diagonal fun _ ↦ (1 / (2 * c_hi))) x :=
        quadFormMat_add_smul SU⁻¹ _ (-1) x
      rw [quadFormMat_diagonal_const] at h1
      have h2 : SU⁻¹ + (-1 : ℝ) • Matrix.diagonal (fun _ : {i // i ∈ U} ↦ (1 / (2 * c_hi))) =
          MU := by
        dsimp [MU]; rw [neg_one_smul]; rfl
      rw [h2] at h1
      linarith
    rw [hq]
    have hlo := hSUinv_band.hlower x
    have hc : c_hi⁻¹ = 1 / c_hi := (one_div c_hi).symm
    rw [hc] at hlo
    linarith
  obtain ⟨hdetMU, _, heqMU⟩ :=
    gaussian_multidim_integral_eq_det MU (isHermitian_of_isSymm hMU_symm)
      (by positivity : 0 < 1 / (2 * c_hi)) hMU_coer
  obtain ⟨hdetSUinv, _, heqSUinv⟩ :=
    gaussian_multidim_integral_eq_det SU⁻¹ (isHermitian_of_isSymm hSUinv_band.hsymm)
      hSUinv_band.hlo_pos hSUinv_band.hlower
  have hnum_eq : (∫ x : {i // i ∈ U} → ℝ,
      Real.exp ((1 / (4 * c_hi)) *
        ∑ i ∈ U, ((if hk : i ∈ U then x ⟨i, hk⟩ else 0) : ℝ) ^ 2) *
        Real.exp (-(1 / 2) * quadFormMat SU⁻¹ x)) = multidimGaussZ MU := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [← Real.exp_add]
    congr 1
    have hsumU : (∑ i ∈ U, ((if hk : i ∈ U then x ⟨i, hk⟩ else 0) : ℝ) ^ 2) =
        ∑ i : {i // i ∈ U}, (x i) ^ 2 := by
      rw [← hin (fun i ↦ ((if hk : i ∈ U then x ⟨i, hk⟩ else 0) : ℝ) ^ 2)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    have hq : quadFormMat MU x = quadFormMat SU⁻¹ x - (1 / (2 * c_hi)) * ∑ i, (x i) ^ 2 := by
      have h1 := quadFormMat_add_smul SU⁻¹
        (Matrix.diagonal fun _ : {i // i ∈ U} ↦ (1 / (2 * c_hi))) (-1) x
      rw [quadFormMat_diagonal_const, neg_one_smul] at h1
      change quadFormMat (SU⁻¹ + -Matrix.diagonal _) x = _ at h1
      rw [← sub_eq_add_neg] at h1
      linarith
    rw [hsumU, hq]
    ring
  unfold covExpect covNorm
  change _ / multidimGaussZ SU⁻¹ ≤ _
  rw [hnum_eq, heqMU, heqSUinv]
  have hcard : Fintype.card {i // i ∈ U} = U.card := Fintype.card_coe U
  rw [hcard]
  have hnum_pos : 0 < (Real.sqrt (2 * Real.pi)) ^ U.card :=
    pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  let AU : Matrix {i // i ∈ U} {i // i ∈ U} ℝ := 1 - (1 / (2 * c_hi)) • SU
  have hSUMU : SU * MU = AU := by
    dsimp [MU, AU]
    rw [Matrix.mul_sub, hSUR]
    congr 1
    ext i j
    simp [Matrix.mul_diagonal, Matrix.smul_apply, mul_comm]
  have hAU_symm : AU.IsSymm := Matrix.isSymm_one.sub (hSU_band.hsymm.smul _)
  have hAU_coer : ∀ x : {i // i ∈ U} → ℝ,
      (1 / 2 : ℝ) * (∑ i, (x i) ^ 2) ≤ quadFormMat AU x := by
    intro x
    have h1 : quadFormMat ((1 : Matrix {i // i ∈ U} {i // i ∈ U} ℝ) +
        (-(1 / (2 * c_hi))) • SU) x =
        quadFormMat 1 x + (-(1 / (2 * c_hi))) * quadFormMat SU x :=
      quadFormMat_add_smul 1 SU (-(1 / (2 * c_hi))) x
    have h1_diag : quadFormMat (1 : Matrix {i // i ∈ U} {i // i ∈ U} ℝ) x =
        ∑ i, (x i) ^ 2 := by
      have h := quadFormMat_diagonal_const (I := {i // i ∈ U}) 1 x
      rw [Matrix.diagonal_one, one_mul] at h
      exact h
    have h2 : (1 : Matrix {i // i ∈ U} {i // i ∈ U} ℝ) + (-(1 / (2 * c_hi))) • SU = AU := by
      dsimp [AU]; rw [neg_smul, ← sub_eq_add_neg]
    rw [h2, h1_diag] at h1
    rw [h1]
    have hup := hSU_band.hupper x
    have hmul : (1 / (2 * c_hi)) * quadFormMat SU x ≤
        (1 / (2 * c_hi)) * (c_hi * ∑ i, (x i) ^ 2) :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    have hsimp : (1 / (2 * c_hi)) * (c_hi * ∑ i, (x i) ^ 2) =
        (1 / 2 : ℝ) * ∑ i, (x i) ^ 2 := by
      field_simp [hchi_pos.ne']
    linarith
  obtain ⟨_, _, heqAU⟩ :=
    gaussian_multidim_integral_eq_det AU (isHermitian_of_isSymm hAU_symm)
      (by norm_num : (0 : ℝ) < 1 / 2) hAU_coer
  let halfId : Matrix {i // i ∈ U} {i // i ∈ U} ℝ := Matrix.diagonal fun _ ↦ (1 / 2 : ℝ)
  obtain ⟨_, hHalf_int, heqHalf⟩ :=
    gaussian_multidim_integral_eq_det halfId (Matrix.isHermitian_diagonal _)
      (by norm_num : (0 : ℝ) < 1 / 2) (fun x ↦ by rw [quadFormMat_diagonal_const])
  have hZ_le : multidimGaussZ AU ≤ multidimGaussZ halfId := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hHalf_int (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [quadFormMat_diagonal_const]
    exact Real.exp_le_exp.mpr (by linarith [hAU_coer x])
  rw [heqAU, heqHalf, hcard] at hZ_le
  have hdetHalf_eq : halfId.det = (1 / 2 : ℝ) ^ U.card := by
    dsimp [halfId]
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hcard]
  have hsqrtHalf : (Real.sqrt (2 * Real.pi)) ^ U.card / Real.sqrt halfId.det =
      (Real.sqrt (2 * Real.pi)) ^ U.card * (Real.sqrt 2) ^ U.card := by
    rw [hdetHalf_eq, Real.sqrt_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_pow, div_inv_eq_mul]
  rw [hsqrtHalf] at hZ_le
  have hinv_sqrt_AU : 1 / Real.sqrt AU.det ≤ (Real.sqrt 2) ^ U.card := by
    have h1 : (Real.sqrt (2 * Real.pi)) ^ U.card * (1 / Real.sqrt AU.det) ≤
        (Real.sqrt (2 * Real.pi)) ^ U.card * (Real.sqrt 2) ^ U.card := by
      simpa [div_eq_mul_one_div] using hZ_le
    exact le_of_mul_le_mul_left h1 hnum_pos
  have hdet_rel : Real.sqrt SU⁻¹.det / Real.sqrt MU.det = 1 / Real.sqrt AU.det := by
    have hdet_prod : SU.det * MU.det = AU.det := by rw [← Matrix.det_mul, hSUMU]
    have hdet_inv : SU.det * SU⁻¹.det = 1 := by rw [← Matrix.det_mul, hSUR, Matrix.det_one]
    have hAU_eq : AU.det = MU.det / SU⁻¹.det := by
      have hSU_eq : SU.det = 1 / SU⁻¹.det := eq_div_of_mul_eq hdetSUinv.ne' hdet_inv
      rw [← hdet_prod, hSU_eq]; ring
    rw [hAU_eq, Real.sqrt_div hdetMU.le, one_div_div]
  have hquot : ((Real.sqrt (2 * Real.pi)) ^ U.card / Real.sqrt MU.det) /
      ((Real.sqrt (2 * Real.pi)) ^ U.card / Real.sqrt SU⁻¹.det) =
      Real.sqrt SU⁻¹.det / Real.sqrt MU.det := by
    field_simp [hnum_pos.ne', (Real.sqrt_pos.mpr hdetMU).ne',
      (Real.sqrt_pos.mpr hdetSUinv).ne']
  rw [hquot, hdet_rel]
  exact hinv_sqrt_AU

/-- **Volume-free sub-Gaussian dominance (`abs_covExpect_le_of_exp_subquad`):**
    If `F` is measurable and `|F v| ≤ B * exp ((1 / (4 * c_hi)) * ∑ i ∈ U, (v i)²)` (`B ≥ 0`),
    then `|covExpect S F| ≤ B * (√2)^|U|` for every `S ∈ CovBand c_lo c_hi`. -/
theorem abs_covExpect_le_of_exp_subquad {B c_lo c_hi : ℝ} (hB : 0 ≤ B) {S : Matrix I I ℝ}
    (hS : CovBand c_lo c_hi S) (U : Finset I) {F : (I → ℝ) → ℝ}
    (hF_meas : AEStronglyMeasurable F (volume : Measure (I → ℝ)))
    (hdom : ∀ v : I → ℝ, |F v| ≤ B * Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ U, (v i) ^ 2)) :
    |covExpect S F| ≤ B * (Real.sqrt 2) ^ U.card := by
  have hchi : 0 < c_hi := lt_of_lt_of_le hS.hlo_pos hS.hle
  obtain ⟨_, _, _, hK⟩ := covBand_inv hS
  have hdom_int : Integrable (fun v : I → ℝ ↦
      (B * Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ U, (v i) ^ 2)) *
        Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)) volume := by
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sum_sq (I := I) (by positivity : 0 < 1 / (4 * c_hi))).const_mul B)
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2))))).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_quadFormMat S⁻¹)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hB,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have hsub : ∑ i ∈ U, (v i) ^ 2 ≤ ∑ i : I, (v i) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (v i)
    have hlo := hK.hlower v
    have hcinv : c_hi⁻¹ = 1 / c_hi := (one_div c_hi).symm
    rw [hcinv] at hlo
    have h1 : (1 / (4 * c_hi)) * ∑ i ∈ U, (v i) ^ 2 ≤
        (1 / (4 * c_hi)) * ∑ i, (v i) ^ 2 :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    linarith
  have hnorm_pos : 0 < covNorm S := covNorm_pos hS
  unfold covExpect
  rw [abs_div, abs_of_pos hnorm_pos, div_le_iff₀ hnorm_pos]
  have h1 : |∫ v : I → ℝ, F v * Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)| ≤
      ∫ v : I → ℝ,
        (B * Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ U, (v i) ^ 2)) *
          Real.exp (-(1 / 2) * quadFormMat S⁻¹ v) := by
    have hle := norm_integral_le_of_norm_le hdom_int (Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hdom v) (Real.exp_pos _).le)
    rwa [Real.norm_eq_abs] at hle
  have hpull : (∫ v : I → ℝ,
      (B * Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ U, (v i) ^ 2)) *
        Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)) =
      B * (covExpect S (fun v ↦ Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ U, (v i) ^ 2)) *
        covNorm S) := by
    unfold covExpect
    rw [div_mul_cancel₀ _ hnorm_pos.ne', ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)
  rw [hpull] at h1
  refine h1.trans ?_
  calc B * (covExpect S (fun v ↦ Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ U, (v i) ^ 2)) *
        covNorm S)
      ≤ B * ((Real.sqrt 2) ^ U.card * covNorm S) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (covExpect_exp_subquad_le hS U) hnorm_pos.le) hB
    _ = B * (Real.sqrt 2) ^ U.card * covNorm S := by ring

omit [DecidableEq I] in
/-- Volume-free covariance block polynomial constant
    `n! * (8 * c_hi)^n * exp(1 / (8 * c_hi)) * (√2)^|coords {a}|`. -/
def covBlockConst {V : Type*} [DecidableEq V] (blk : I → V) (c_hi : ℝ) (a : V) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (8 * c_hi) ^ n * Real.exp (1 / (8 * c_hi)) *
    (Real.sqrt 2) ^ (coords blk {a}).card

omit [DecidableEq I] in
theorem covBlockConst_pos {V : Type*} [DecidableEq V] (blk : I → V) {c_hi : ℝ} (hchi : 0 < c_hi)
    (a : V) (n : ℕ) : 0 < covBlockConst blk c_hi a n := by
  unfold covBlockConst
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hpow : 0 < (8 * c_hi) ^ n := pow_pos (by positivity) n
  positivity

/-- **Volume-free covariance dominance on any cluster `X` (`abs_covExpect_le_of_blockDom`):**
    If `F` is measurable and `BlockDom blk X m β F` (`|F v| ≤ β ∏_{a ∈ X} (1 + bsq a v)^{m a}`),
    then for every `S ∈ CovBand c_lo c_hi`,
    `|covExpect S F| ≤ β ∏_{a ∈ X} covBlockConst blk c_hi a (m a)`,
    with zero factor of `|I|` or `c_lo⁻¹`. -/
theorem abs_covExpect_le_of_blockDom {V : Type*} [DecidableEq V] (blk : I → V) (X : Finset V)
    (m : V → ℕ) {β c_lo c_hi : ℝ} (hβ : 0 ≤ β) {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S)
    {F : (I → ℝ) → ℝ} (hF_meas : AEStronglyMeasurable F (volume : Measure (I → ℝ)))
    (hdom : BlockDom blk X m β F) :
    |covExpect S F| ≤ β * ∏ a ∈ X, covBlockConst blk c_hi a (m a) := by
  have hchi : 0 < c_hi := lt_of_lt_of_le hS.hlo_pos hS.hle
  have h2c : 0 < 1 / (2 * c_hi) := by positivity
  have hpoly_exp : ∀ (a : V) (v : I → ℝ),
      (1 + bsq blk a v) ^ (m a) ≤
        ((m a).factorial : ℝ) * (8 * c_hi) ^ (m a) * Real.exp (1 / (8 * c_hi)) *
          Real.exp ((1 / (4 * c_hi)) * bsq blk a v) := by
    intro a v
    have hs : 0 ≤ bsq blk a v := bsq_nonneg blk a v
    have h1 := one_add_pow_mul_exp_neg_le h2c hs (m a)
    have hdiv1 : 4 / (1 / (2 * c_hi)) = 8 * c_hi := by field_simp [hchi.ne']; ring
    have hdiv2 : (1 / (2 * c_hi)) / 4 = 1 / (8 * c_hi) := by field_simp [hchi.ne']; ring
    have hdiv3 : -((1 / (2 * c_hi)) / 2) * bsq blk a v = -(1 / (4 * c_hi)) * bsq blk a v := by
      field_simp [hchi.ne']; ring
    have hdiv4 : -((1 / (2 * c_hi)) / 4) * bsq blk a v = -(1 / (8 * c_hi)) * bsq blk a v := by
      field_simp [hchi.ne']; ring
    rw [hdiv1, hdiv2, hdiv3, hdiv4] at h1
    have hmul :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((1 / (4 * c_hi)) * bsq blk a v)).le
    have hlhs : (1 + bsq blk a v) ^ (m a) * Real.exp (-(1 / (4 * c_hi)) * bsq blk a v) *
        Real.exp ((1 / (4 * c_hi)) * bsq blk a v) = (1 + bsq blk a v) ^ (m a) := by
      rw [mul_assoc, ← Real.exp_add]
      have hz : -(1 / (4 * c_hi)) * bsq blk a v + (1 / (4 * c_hi)) * bsq blk a v = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]
    have hrhs_le : Real.exp (-(1 / (8 * c_hi)) * bsq blk a v) *
        Real.exp ((1 / (4 * c_hi)) * bsq blk a v) ≤
        Real.exp ((1 / (4 * c_hi)) * bsq blk a v) := by
      have hle1 : Real.exp (-(1 / (8 * c_hi)) * bsq blk a v) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs, show 0 < 1 / (8 * c_hi) by positivity])
      exact (mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le).trans_eq (one_mul _)
    rw [hlhs] at hmul
    refine hmul.trans ?_
    rw [mul_assoc (((m a).factorial : ℝ) * (8 * c_hi) ^ (m a) * Real.exp (1 / (8 * c_hi)))]
    exact mul_le_mul_of_nonneg_left hrhs_le (by positivity)
  set C_prod : ℝ := ∏ a ∈ X,
    (((m a).factorial : ℝ) * (8 * c_hi) ^ (m a) * Real.exp (1 / (8 * c_hi)))
  have hC_nn : 0 ≤ β * C_prod := mul_nonneg hβ (Finset.prod_nonneg fun a _ ↦ by positivity)
  have hpt : ∀ v : I → ℝ,
      |F v| ≤ (β * C_prod) *
        Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ coords blk X, (v i) ^ 2) := by
    intro v
    have hp : ∏ a ∈ X, (1 + bsq blk a v) ^ (m a) ≤
        ∏ a ∈ X, (((m a).factorial : ℝ) * (8 * c_hi) ^ (m a) * Real.exp (1 / (8 * c_hi)) *
          Real.exp ((1 / (4 * c_hi)) * bsq blk a v)) :=
      Finset.prod_le_prod₀ (fun a _ ↦ pow_nonneg (by linarith [bsq_nonneg blk a v]) _)
        (fun a _ ↦ hpoly_exp a v)
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
      ← sum_sq_coords blk X v] at hp
    calc |F v| ≤ β * ∏ a ∈ X, (1 + bsq blk a v) ^ (m a) := hdom v
      _ ≤ β * (C_prod * Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ coords blk X, (v i) ^ 2)) :=
          mul_le_mul_of_nonneg_left hp hβ
      _ = (β * C_prod) * Real.exp ((1 / (4 * c_hi)) * ∑ i ∈ coords blk X, (v i) ^ 2) := by ring
  have hcard_X : (coords blk X).card = ∑ a ∈ X, (coords blk {a}).card := by
    have h := sum_coords_eq_sum_blocks blk X (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hpow_prod : (Real.sqrt 2) ^ (coords blk X).card =
      ∏ a ∈ X, (Real.sqrt 2) ^ (coords blk {a}).card := by
    rw [hcard_X]
    induction X using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, pow_add, Finset.prod_insert ha, ih]
  have hcomb : C_prod * ∏ a ∈ X, (Real.sqrt 2) ^ (coords blk {a}).card =
      ∏ a ∈ X, covBlockConst blk c_hi a (m a) := by
    dsimp [C_prod, covBlockConst]
    rw [← Finset.prod_mul_distrib]
  refine (abs_covExpect_le_of_exp_subquad hC_nn hS (coords blk X) hF_meas hpt).trans_eq ?_
  rw [hpow_prod, mul_assoc, hcomb]

end MarginalBounds

/-! ## Section 4. Iterated coordinate derivatives, smooth polynomial growth, and Stein's IBP -/

section SteinAndDerivatives

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- Coordinate directional derivative `∂_u Φ(v) = lineDeriv ℝ Φ v (Pi.single u 1)`. -/
def coordDirDeriv (u : I) (Φ : (I → ℝ) → ℝ) (v : I → ℝ) : ℝ :=
  lineDeriv ℝ Φ v (Pi.single u 1)

omit [Fintype I] in
theorem coordDirDeriv_eq_fderiv (u : I) {Φ : (I → ℝ) → ℝ} {v : I → ℝ}
    (hΦ : DifferentiableAt ℝ Φ v) :
    coordDirDeriv u Φ v = fderiv ℝ Φ v (Pi.single u 1) :=
  hΦ.lineDeriv_eq_fderiv

theorem contDiff_coordDirDeriv (u : I) {Φ : (I → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (coordDirDeriv u Φ) := by
  have heq : coordDirDeriv u Φ = fun v ↦ fderiv ℝ Φ v (Pi.single u 1) :=
    funext fun v ↦ coordDirDeriv_eq_fderiv u ((hΦ.differentiable (by simp)) v)
  rw [heq]
  exact (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [Fintype I] in
theorem coordDirDeriv_const (u : I) (c : ℝ) :
    coordDirDeriv u (fun _ : I → ℝ ↦ c) = fun _ ↦ 0 := by
  funext v
  simp [coordDirDeriv, lineDeriv]

theorem coordDirDeriv_add (u : I) {Φ Ψ : (I → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) (v : I → ℝ) :
    coordDirDeriv u (fun x ↦ Φ x + Ψ x) v = coordDirDeriv u Φ v + coordDirDeriv u Ψ v := by
  have hdΦ : DifferentiableAt ℝ Φ v := (hΦ.differentiable (by simp)) v
  have hdΨ : DifferentiableAt ℝ Ψ v := (hΨ.differentiable (by simp)) v
  rw [coordDirDeriv_eq_fderiv u (hdΦ.add hdΨ), coordDirDeriv_eq_fderiv u hdΦ,
    coordDirDeriv_eq_fderiv u hdΨ]
  exact congrArg (fun L : (I → ℝ) →L[ℝ] ℝ ↦ L (Pi.single u 1))
    (hdΦ.hasFDerivAt.add hdΨ.hasFDerivAt).fderiv

theorem coordDirDeriv_mul (u : I) {Φ Ψ : (I → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) (v : I → ℝ) :
    coordDirDeriv u (fun x ↦ Φ x * Ψ x) v =
      coordDirDeriv u Φ v * Ψ v + Φ v * coordDirDeriv u Ψ v := by
  have hdΦ : DifferentiableAt ℝ Φ v := (hΦ.differentiable (by simp)) v
  have hdΨ : DifferentiableAt ℝ Ψ v := (hΨ.differentiable (by simp)) v
  rw [coordDirDeriv_eq_fderiv u (hdΦ.mul hdΨ), coordDirDeriv_eq_fderiv u hdΦ,
    coordDirDeriv_eq_fderiv u hdΨ]
  have h := congrArg (fun L : (I → ℝ) →L[ℝ] ℝ ↦ L (Pi.single u 1))
    (hdΦ.hasFDerivAt.mul hdΨ.hasFDerivAt).fderiv
  refine h.trans ?_
  change Φ v * fderiv ℝ Ψ v (Pi.single u 1) + Ψ v * fderiv ℝ Φ v (Pi.single u 1) = _
  ring

omit [Fintype I] in
theorem coordDirDeriv_eq_zero_of_not_mem {u : I} {U : Finset I} (hu : u ∉ U)
    {Φ : (I → ℝ) → ℝ} (hΦ : DepOn Φ U) (v : I → ℝ) :
    coordDirDeriv u Φ v = 0 := by
  unfold coordDirDeriv lineDeriv
  have hconst : (fun t : ℝ ↦ Φ (v + t • Pi.single u 1)) = fun _ ↦ Φ v := by
    funext t
    refine hΦ _ _ fun i hi ↦ ?_
    have hiu : i ≠ u := fun h ↦ hu (h ▸ hi)
    simp [Pi.single_eq_of_ne hiu]
  rw [hconst, deriv_const]

omit [Fintype I] in
theorem depOn_coordDirDeriv_of_mem {u : I} {U : Finset I} {Φ : (I → ℝ) → ℝ}
    (hΦ : DepOn Φ U) : DepOn (coordDirDeriv u Φ) U := by
  intro v v' hvv'
  by_cases hu : u ∈ U
  · unfold coordDirDeriv lineDeriv
    have hfun : (fun t : ℝ ↦ Φ (v + t • Pi.single u 1)) =
        fun t : ℝ ↦ Φ (v' + t • Pi.single u 1) := by
      funext t
      refine hΦ _ _ fun i hi ↦ ?_
      simp [hvv' i hi]
    rw [hfun]
  · rw [coordDirDeriv_eq_zero_of_not_mem hu hΦ v, coordDirDeriv_eq_zero_of_not_mem hu hΦ v']

theorem coordDirDeriv_mul_of_disjoint {U W : Finset I} (hdisj : Disjoint U W)
    {u w : I} (hu : u ∈ U) (hw : w ∈ W) {Φ Ψ : (I → ℝ) → ℝ}
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hΦ : DepOn Φ U) (hΨ : DepOn Ψ W) :
    (∀ v, coordDirDeriv w (coordDirDeriv u (fun x ↦ Φ x * Ψ x)) v =
      coordDirDeriv u Φ v * coordDirDeriv w Ψ v) ∧
    (∀ v, coordDirDeriv u (coordDirDeriv w (fun x ↦ Φ x * Ψ x)) v =
      coordDirDeriv u Φ v * coordDirDeriv w Ψ v) := by
  have huW : u ∉ W := Finset.disjoint_left.mp hdisj hu
  have hwU : w ∉ U := Finset.disjoint_right.mp hdisj hw
  have h1 : coordDirDeriv u (fun x ↦ Φ x * Ψ x) = fun x ↦ coordDirDeriv u Φ x * Ψ x := by
    funext x
    rw [coordDirDeriv_mul u hΦ_cd hΨ_cd x, coordDirDeriv_eq_zero_of_not_mem huW hΨ x,
      mul_zero, add_zero]
  have h2 : coordDirDeriv w (fun x ↦ Φ x * Ψ x) = fun x ↦ Φ x * coordDirDeriv w Ψ x := by
    funext x
    rw [coordDirDeriv_mul w hΦ_cd hΨ_cd x, coordDirDeriv_eq_zero_of_not_mem hwU hΦ x,
      zero_mul, zero_add]
  constructor
  · intro v
    rw [h1, coordDirDeriv_mul w (contDiff_coordDirDeriv u hΦ_cd) hΨ_cd v,
      coordDirDeriv_eq_zero_of_not_mem hwU (depOn_coordDirDeriv_of_mem hΦ) v,
      zero_mul, zero_add]
  · intro v
    rw [h2, coordDirDeriv_mul u hΦ_cd (contDiff_coordDirDeriv w hΨ_cd) v,
      coordDirDeriv_eq_zero_of_not_mem huW (depOn_coordDirDeriv_of_mem hΨ) v,
      mul_zero, add_zero]

/-- Product rule along a finite product of pairwise disjointly supported smooth block factors. -/
theorem coordDirDeriv_finset_prod_of_block {V : Type*} [DecidableEq V] (blk : I → V)
    (R : Finset V) {g : V → (I → ℝ) → ℝ}
    (hg_dep : ∀ b, DepOn (g b) (coords blk {b}))
    (hg_cd : ∀ b, ContDiff ℝ ∞ (g b))
    (w : I) (v : I → ℝ) :
    coordDirDeriv w (fun x ↦ ∏ b ∈ R, g b x) v =
      if blk w ∈ R then
        coordDirDeriv w (g (blk w)) v * ∏ b ∈ R.erase (blk w), g b v
      else 0 := by
  by_cases hwR : blk w ∈ R
  · rw [if_pos hwR]
    have hsplit : (fun x : I → ℝ ↦ ∏ b ∈ R, g b x) =
        fun x ↦ g (blk w) x * ∏ b ∈ R.erase (blk w), g b x :=
      funext fun x ↦ (Finset.mul_prod_erase R (fun b ↦ g b x) hwR).symm
    rw [hsplit]
    have hrest_dep :
        DepOn (fun x ↦ ∏ b ∈ R.erase (blk w), g b x) (coords blk (R.erase (blk w))) :=
      DepOn.finset_prod (R.erase (blk w)) g fun b hb ↦
        (hg_dep b).mono (fun i hi ↦ mem_coords.mpr
          ((Finset.mem_singleton.mp (mem_coords.mp hi)) ▸ hb))
    have hw_not : w ∉ coords blk (R.erase (blk w)) := by
      rw [mem_coords]; exact Finset.notMem_erase (blk w) R
    have hrest_cd : ContDiff ℝ ∞ (fun x ↦ ∏ b ∈ R.erase (blk w), g b x) := by
      induction (R.erase (blk w)) using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : I → ℝ ↦ (1 : ℝ))
      | insert a s ha ih =>
        have heq : (fun x ↦ ∏ b ∈ insert a s, g b x) =
            fun x ↦ g a x * ∏ b ∈ s, g b x := funext fun x ↦ Finset.prod_insert ha
        rw [heq]; exact (hg_cd a).mul ih
    rw [coordDirDeriv_mul w (hg_cd (blk w)) hrest_cd v,
      coordDirDeriv_eq_zero_of_not_mem hw_not hrest_dep v, mul_zero, add_zero]
  · rw [if_neg hwR]
    have hdep : DepOn (fun x ↦ ∏ b ∈ R, g b x) (coords blk R) :=
      DepOn.finset_prod R g fun b hb ↦
        (hg_dep b).mono (fun i hi ↦ mem_coords.mpr
          ((Finset.mem_singleton.mp (mem_coords.mp hi)) ▸ hb))
    have hw_not : w ∉ coords blk R := by rw [mem_coords]; exact hwR
    exact coordDirDeriv_eq_zero_of_not_mem hw_not hdep v

omit [Fintype I] in
/-- Iterated coordinate directional derivative along `L : List I` (head applied last). -/
def itCoordD (L : List I) (Φ : (I → ℝ) → ℝ) : (I → ℝ) → ℝ :=
  L.foldr coordDirDeriv Φ

omit [Fintype I] in
theorem itCoordD_nil (Φ : (I → ℝ) → ℝ) : itCoordD ([] : List I) Φ = Φ := rfl

omit [Fintype I] in
theorem itCoordD_cons (u : I) (L : List I) (Φ : (I → ℝ) → ℝ) :
    itCoordD (u :: L) Φ = coordDirDeriv u (itCoordD L Φ) := rfl

omit [Fintype I] in
theorem itCoordD_append (L₁ L₂ : List I) (Φ : (I → ℝ) → ℝ) :
    itCoordD (L₁ ++ L₂) Φ = itCoordD L₁ (itCoordD L₂ Φ) :=
  List.foldr_append

theorem contDiff_itCoordD (L : List I) {Φ : (I → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (itCoordD L Φ) := by
  induction L with
  | nil => exact hΦ
  | cons u L ih => exact contDiff_coordDirDeriv u ih

omit [Fintype I] in
theorem depOn_itCoordD (L : List I) {U : Finset I} {Φ : (I → ℝ) → ℝ} (hΦ : DepOn Φ U) :
    DepOn (itCoordD L Φ) U := by
  induction L with
  | nil => exact hΦ
  | cons u L ih => exact depOn_coordDirDeriv_of_mem ih

omit [Fintype I] in
/-- Iterated coordinate derivative with head applied first (`foldl`), used for Leibniz induction. -/
def itCoordR (L : List I) (Φ : (I → ℝ) → ℝ) : (I → ℝ) → ℝ :=
  L.foldl (fun g u ↦ coordDirDeriv u g) Φ

omit [Fintype I] in
theorem itCoordD_eq_itCoordR_reverse (L : List I) (Φ : (I → ℝ) → ℝ) :
    itCoordD L Φ = itCoordR L.reverse Φ := by
  unfold itCoordD itCoordR
  rw [List.foldl_reverse]

theorem itCoordR_add (L : List I) : ∀ {Φ Ψ : (I → ℝ) → ℝ},
    ContDiff ℝ ∞ Φ → ContDiff ℝ ∞ Ψ →
    itCoordR L (fun x ↦ Φ x + Ψ x) = fun x ↦ itCoordR L Φ x + itCoordR L Ψ x := by
  induction L with
  | nil => intro Φ Ψ _ _; rfl
  | cons u L ih =>
    intro Φ Ψ hΦ hΨ
    change itCoordR L (coordDirDeriv u (fun x ↦ Φ x + Ψ x)) = _
    have heq : coordDirDeriv u (fun x ↦ Φ x + Ψ x) =
        fun x ↦ coordDirDeriv u Φ x + coordDirDeriv u Ψ x :=
      funext (coordDirDeriv_add u hΦ hΨ)
    rw [heq]
    exact ih (contDiff_coordDirDeriv u hΦ) (contDiff_coordDirDeriv u hΨ)

/-- Smooth functions `(I → ℝ) → ℝ` with polynomial growth of all iterated coordinate
    derivatives. -/
structure SmoothPolyGrowth (Φ : (I → ℝ) → ℝ) : Prop where
  hcd : ContDiff ℝ ∞ Φ
  hpoly : ∀ L : List I, ∃ (B : ℝ) (k : ℕ), ∀ v : I → ℝ,
    |itCoordD L Φ v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k

theorem smoothPolyGrowth_const (c : ℝ) : SmoothPolyGrowth (fun _ : I → ℝ ↦ c) := by
  refine ⟨contDiff_const, fun L ↦ ?_⟩
  cases L with
  | nil =>
    refine ⟨|c|, 0, fun v ↦ by simp [itCoordD]⟩
  | cons u L =>
    have hconst : ∃ c' : ℝ, itCoordD L (fun _ : I → ℝ ↦ c) = fun _ ↦ c' := by
      induction L with
      | nil => exact ⟨c, rfl⟩
      | cons w M ih =>
        obtain ⟨c', hc'⟩ := ih
        exact ⟨0, by rw [itCoordD_cons, hc', coordDirDeriv_const]⟩
    obtain ⟨c', hc'⟩ := hconst
    refine ⟨0, 0, fun v ↦ ?_⟩
    rw [itCoordD_cons, hc', coordDirDeriv_const]
    simp

theorem SmoothPolyGrowth.toPolyGrowth {Φ : (I → ℝ) → ℝ} (hΦ : SmoothPolyGrowth Φ) :
    PolyGrowth Φ := by
  obtain ⟨B, k, hBk⟩ := hΦ.hpoly []
  exact ⟨hΦ.hcd.continuous.aestronglyMeasurable, B, k, hBk⟩

theorem SmoothPolyGrowth.coordDirDeriv (u : I) {Φ : (I → ℝ) → ℝ} (hΦ : SmoothPolyGrowth Φ) :
    SmoothPolyGrowth (coordDirDeriv u Φ) := by
  refine ⟨contDiff_coordDirDeriv u hΦ.hcd, fun L ↦ ?_⟩
  obtain ⟨B, k, hBk⟩ := hΦ.hpoly (L ++ [u])
  refine ⟨B, k, fun v ↦ ?_⟩
  have heq : itCoordD L (MassiveCovarianceClusterPeelingAndCombesThomasDecay4D.coordDirDeriv u Φ) =
      itCoordD (L ++ [u]) Φ := (itCoordD_append L [u] Φ).symm
  rw [heq]
  exact hBk v

theorem SmoothPolyGrowth.mul {Φ Ψ : (I → ℝ) → ℝ}
    (hΦ : SmoothPolyGrowth Φ) (hΨ : SmoothPolyGrowth Ψ) :
    SmoothPolyGrowth (fun v ↦ Φ v * Ψ v) := by
  have hR : ∀ (L : List I) {A B : (I → ℝ) → ℝ}, SmoothPolyGrowth A → SmoothPolyGrowth B →
      ∃ (C : ℝ) (m : ℕ), ∀ v : I → ℝ,
        |itCoordR L (fun x ↦ A x * B x) v| ≤ C * (1 + ∑ i, (v i) ^ 2) ^ m := by
    intro L
    induction L with
    | nil =>
      intro A B hA hB
      obtain ⟨CA, kA, hkA⟩ := hA.hpoly []
      obtain ⟨CB, kB, hkB⟩ := hB.hpoly []
      have hCA : 0 ≤ CA := nonneg_of_polyBound hkA
      refine ⟨CA * CB, kA + kB, fun v ↦ ?_⟩
      change |A v * B v| ≤ _
      rw [abs_mul, pow_add]
      calc |A v| * |B v|
          ≤ (CA * (1 + ∑ i, (v i) ^ 2) ^ kA) * (CB * (1 + ∑ i, (v i) ^ 2) ^ kB) :=
            mul_le_mul (hkA v) (hkB v) (abs_nonneg _)
              (mul_nonneg hCA (pow_nonneg
                (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (v i)]) _))
        _ = CA * CB * ((1 + ∑ i, (v i) ^ 2) ^ kA * (1 + ∑ i, (v i) ^ 2) ^ kB) := by ring
    | cons u L ih =>
      intro A B hA hB
      obtain ⟨C₁, m₁, hm₁⟩ := ih (hA.coordDirDeriv u) hB
      obtain ⟨C₂, m₂, hm₂⟩ := ih hA (hB.coordDirDeriv u)
      have hC₁ : 0 ≤ C₁ := nonneg_of_polyBound hm₁
      have hC₂ : 0 ≤ C₂ := nonneg_of_polyBound hm₂
      refine ⟨C₁ + C₂, max m₁ m₂, fun v ↦ ?_⟩
      change |itCoordR L (MassiveCovarianceClusterPeelingAndCombesThomasDecay4D.coordDirDeriv u
        (fun x ↦ A x * B x)) v| ≤ _
      have hprod : MassiveCovarianceClusterPeelingAndCombesThomasDecay4D.coordDirDeriv u
          (fun x ↦ A x * B x) =
          fun x ↦ MassiveCovarianceClusterPeelingAndCombesThomasDecay4D.coordDirDeriv u A x * B x +
            A x * MassiveCovarianceClusterPeelingAndCombesThomasDecay4D.coordDirDeriv u B x :=
        funext (coordDirDeriv_mul u hA.hcd hB.hcd)
      rw [hprod, itCoordR_add L ((contDiff_coordDirDeriv u hA.hcd).mul hB.hcd)
        (hA.hcd.mul (contDiff_coordDirDeriv u hB.hcd))]
      have h1base : 1 ≤ 1 + ∑ i, (v i) ^ 2 := by
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (v i)]
      have hp1 : (1 + ∑ i, (v i) ^ 2) ^ m₁ ≤ (1 + ∑ i, (v i) ^ 2) ^ max m₁ m₂ :=
        pow_le_pow_right₀ h1base (le_max_left m₁ m₂)
      have hp2 : (1 + ∑ i, (v i) ^ 2) ^ m₂ ≤ (1 + ∑ i, (v i) ^ 2) ^ max m₁ m₂ :=
        pow_le_pow_right₀ h1base (le_max_right m₁ m₂)
      calc |itCoordR L (fun x ↦
              MassiveCovarianceClusterPeelingAndCombesThomasDecay4D.coordDirDeriv u A x * B x) v +
            itCoordR L (fun x ↦
              A x * MassiveCovarianceClusterPeelingAndCombesThomasDecay4D.coordDirDeriv u B x) v|
          ≤ C₁ * (1 + ∑ i, (v i) ^ 2) ^ m₁ + C₂ * (1 + ∑ i, (v i) ^ 2) ^ m₂ :=
            (abs_add_le _ _).trans (add_le_add (hm₁ v) (hm₂ v))
        _ ≤ C₁ * (1 + ∑ i, (v i) ^ 2) ^ max m₁ m₂ +
            C₂ * (1 + ∑ i, (v i) ^ 2) ^ max m₁ m₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hp1 hC₁) (mul_le_mul_of_nonneg_left hp2 hC₂)
        _ = (C₁ + C₂) * (1 + ∑ i, (v i) ^ 2) ^ max m₁ m₂ := by ring
  refine ⟨hΦ.hcd.mul hΨ.hcd, fun L ↦ ?_⟩
  obtain ⟨C, m, hm⟩ := hR L.reverse hΦ hΨ
  refine ⟨C, m, fun v ↦ ?_⟩
  rw [itCoordD_eq_itCoordR_reverse]
  exact hm v

theorem SmoothPolyGrowth.finset_prod {ι : Type*} (s : Finset ι) (g : ι → (I → ℝ) → ℝ)
    (hg : ∀ b ∈ s, SmoothPolyGrowth (g b)) :
    SmoothPolyGrowth (fun v ↦ ∏ b ∈ s, g b v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using smoothPolyGrowth_const (I := I) 1
  | insert a t ha ih =>
    have heq : (fun v : I → ℝ ↦ ∏ b ∈ insert a t, g b v) =
        fun v ↦ g a v * ∏ b ∈ t, g b v := funext fun v ↦ Finset.prod_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self a t)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- **Stein's Gaussian Integration-by-Parts Identity (`stein_gaussian_ibp`):**
    For any symmetric matrix `K` with `c ‖v‖² ≤ quadFormMat K v` (`c > 0`), coordinate `u : I`,
    and smooth `Ψ : (I → ℝ) → ℝ` of polynomial growth (`|Ψ v| ≤ B (1 + ‖v‖²)^k`,
    `|coordDirDeriv u Ψ v| ≤ B' (1 + ‖v‖²)^k'`),
    `∫ Ψ(v) * (K.mulVec v)_u * exp (-(1/2) vᵀ K v) dv =
      ∫ (coordDirDeriv u Ψ)(v) * exp (-(1/2) vᵀ K v) dv`. -/
theorem stein_gaussian_ibp {K : Matrix I I ℝ} (hK_symm : K.IsSymm) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat K v)
    (u : I) {Ψ : (I → ℝ) → ℝ} (hΨ_cd : ContDiff ℝ ∞ Ψ)
    {B B' : ℝ} {k k' : ℕ}
    (hΨ_bd : ∀ v, |Ψ v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k)
    (hdΨ_bd : ∀ v, |coordDirDeriv u Ψ v| ≤ B' * (1 + ∑ i, (v i) ^ 2) ^ k') :
    (∫ v : I → ℝ, Ψ v * (K.mulVec v u) * Real.exp (-(1 / 2) * quadFormMat K v)) =
      ∫ v : I → ℝ, coordDirDeriv u Ψ v * Real.exp (-(1 / 2) * quadFormMat K v) := by
  have hB : 0 ≤ B := nonneg_of_polyBound hΨ_bd
  have hKM : 0 ≤ ∑ j : I, |K u j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hlhs_bd : ∀ v : I → ℝ,
      |Ψ v * (K.mulVec v u)| ≤ B * (∑ j, |K u j|) * (1 + ∑ i, (v i) ^ 2) ^ (k + 1) := by
    intro v
    have hKv : |K.mulVec v u| ≤ (∑ j, |K u j|) * (1 + ∑ i, (v i) ^ 2) := by
      unfold Matrix.mulVec dotProduct
      calc |∑ j, K u j * v j|
          ≤ ∑ j, |K u j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |K u j| * (1 + ∑ i, (v i) ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hvj : |v j| ≤ 1 + (v j) ^ 2 := by
              nlinarith [sq_abs (v j), sq_nonneg (|v j| - 1), abs_nonneg (v j)]
            have hj_le : (v j) ^ 2 ≤ ∑ i, (v i) ^ 2 :=
              Finset.single_le_sum (f := fun i ↦ (v i) ^ 2) (fun i _ ↦ sq_nonneg _)
                (Finset.mem_univ j)
            exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = (∑ j, |K u j|) * (1 + ∑ i, (v i) ^ 2) := (Finset.sum_mul _ _ _).symm
    rw [abs_mul]
    have h1nn : 0 ≤ 1 + ∑ i, (v i) ^ 2 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (v i)]
    calc |Ψ v| * |K.mulVec v u|
        ≤ (B * (1 + ∑ i, (v i) ^ 2) ^ k) * ((∑ j, |K u j|) * (1 + ∑ i, (v i) ^ 2)) :=
          mul_le_mul (hΨ_bd v) hKv (abs_nonneg _) (mul_nonneg hB (pow_nonneg h1nn k))
      _ = B * (∑ j, |K u j|) * (1 + ∑ i, (v i) ^ 2) ^ (k + 1) := by ring
  have hint_lhs : Integrable
      (fun v : I → ℝ ↦ Ψ v * (K.mulVec v u) * Real.exp (-(1 / 2) * quadFormMat K v)) volume := by
    have hcont_Ku : Continuous (fun v : I → ℝ ↦ K.mulVec v u) :=
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact integrable_gaussWeight_of_polyBound K (fun v ↦ Ψ v * K.mulVec v u)
      ((hΨ_cd.continuous.mul hcont_Ku).aestronglyMeasurable) hlhs_bd hc hco
  have hint_rhs : Integrable
      (fun v : I → ℝ ↦ coordDirDeriv u Ψ v * Real.exp (-(1 / 2) * quadFormMat K v)) volume :=
    integrable_gaussWeight_of_polyBound K (coordDirDeriv u Ψ)
      ((contDiff_coordDirDeriv u hΨ_cd).continuous.aestronglyMeasurable) hdΨ_bd hc hco
  rw [← sub_eq_zero, ← integral_sub hint_lhs hint_rhs]
  let G : (I → ℝ) → ℝ := fun v ↦
    (Ψ v * (K.mulVec v u) - coordDirDeriv u Ψ v) * Real.exp (-(1 / 2) * quadFormMat K v)
  change ∫ v : I → ℝ, G v = 0
  have hintG : Integrable G volume :=
    (hint_lhs.sub hint_rhs).congr (Filter.Eventually.of_forall fun v ↦ by dsimp [G]; ring)
  have hmp := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : I ↦ ℝ)
    (fun i ↦ i = u)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) (fun i ↦ i = u)
  rw [← hmp.integral_comp' (G ∘ e.symm), MeasureTheory.Measure.volume_eq_prod]
  have hint_prod : Integrable (G ∘ e.symm)
      ((volume : Measure ({i // i = u} → ℝ)).prod (volume : Measure ({i // i ≠ u} → ℝ))) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hmp.symm.integrable_comp_of_integrable hintG
  rw [integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have huniq : Unique {i : I // i = u} :=
    { default := ⟨u, rfl⟩, uniq := fun ⟨i, hi⟩ ↦ Subtype.ext hi }
  have hmp1 := @MeasureTheory.volume_preserving_funUnique {i : I // i = u} ℝ huniq _ _
  let mkV : ℝ → (I → ℝ) := fun s ↦ e.symm (fun _ ↦ s, y)
  have hmkV_eq : ∀ s : ℝ, mkV s = Function.update (mkV 0) u s := by
    intro s
    ext i
    by_cases hi : i = u
    · subst hi; simp [mkV, e, MeasurableEquiv.piEquivPiSubtypeProd]
    · simp [mkV, e, MeasurableEquiv.piEquivPiSubtypeProd, hi, Function.update_of_ne hi]
  have h1d : (∫ x : {i // i = u} → ℝ, (G ∘ e.symm) (x, y)) = ∫ s : ℝ, G (mkV s) := by
    have h := hmp1.integral_comp' (fun s : ℝ ↦ (G ∘ e.symm) (fun _ ↦ s, y))
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans h
    have hx : x = fun _ ↦ x ⟨u, rfl⟩ := by ext ⟨i, hi⟩; subst hi; rfl
    conv_lhs => rw [hx]
    rfl
  rw [h1d]
  let h : ℝ → ℝ := fun s ↦ -(Ψ (mkV s) * Real.exp (-(1 / 2) * quadFormMat K (mkV s)))
  have hmkV_lin : ∀ s : ℝ, mkV s = mkV 0 + s • Pi.single u 1 := by
    intro s
    rw [hmkV_eq s]
    ext i
    by_cases hi : i = u
    · subst hi
      have h0 : mkV 0 u = 0 := by simp [mkV, e, MeasurableEquiv.piEquivPiSubtypeProd]
      simp [h0]
    · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  have hderiv_q : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ quadFormMat K (mkV r)) (2 * K.mulVec (mkV s) u) s := by
    intro s
    have hq_poly : ∀ r : ℝ, quadFormMat K (mkV r) =
        quadFormMat K (mkV 0) + 2 * r * K.mulVec (mkV 0) u + r ^ 2 * K u u := by
      intro r
      rw [hmkV_lin r]
      unfold quadFormMat Matrix.mulVec dotProduct
      have hsym : ∀ i j, K j i = K i j := fun i j ↦ isSymm_apply hK_symm j i
      calc ∑ i, ∑ j, (mkV 0 i + r * Pi.single u 1 i) * K i j *
              (mkV 0 j + r * Pi.single u 1 j)
          = (∑ i, ∑ j, mkV 0 i * K i j * mkV 0 j) +
            r * (∑ i, ∑ j, mkV 0 i * K i j * Pi.single u 1 j) +
            r * (∑ i, ∑ j, Pi.single u 1 i * K i j * mkV 0 j) +
            r ^ 2 * (∑ i, ∑ j, Pi.single u 1 i * K i j * Pi.single u 1 j) := by
            simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = quadFormMat K (mkV 0) + 2 * r * (∑ j, K u j * mkV 0 j) + r ^ 2 * K u u := by
            have hs1 : (∑ i, ∑ j, mkV 0 i * K i j * Pi.single u 1 j) =
                ∑ i, K u i * mkV 0 i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single u]
              · simp [hsym i u]; ring
              · intro j _ hju; simp [Pi.single_eq_of_ne hju]
              · intro hh; exact absurd (Finset.mem_univ u) hh
            have hs2 : (∑ i, ∑ j, Pi.single u 1 i * K i j * mkV 0 j) =
                ∑ j, K u j * mkV 0 j := by
              rw [Finset.sum_eq_single u]
              · refine Finset.sum_congr rfl fun j _ ↦ by simp
              · intro i _ hiu
                exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hiu]
              · intro hh; exact absurd (Finset.mem_univ u) hh
            have hs3 : (∑ i, ∑ j, Pi.single u 1 i * K i j * Pi.single u 1 j) = K u u := by
              rw [Finset.sum_eq_single u]
              · rw [Finset.sum_eq_single u]
                · simp
                · intro j _ hju; simp [Pi.single_eq_of_ne hju]
                · intro hh; exact absurd (Finset.mem_univ u) hh
              · intro i _ hiu
                exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hiu]
              · intro hh; exact absurd (Finset.mem_univ u) hh
            rw [hs1, hs2, hs3]
            unfold quadFormMat
            ring
    have hKu_s : K.mulVec (mkV s) u = K.mulVec (mkV 0) u + s * K u u := by
      rw [hmkV_lin s, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      congr 2
      unfold Matrix.mulVec dotProduct
      rw [Finset.sum_eq_single u]
      · simp
      · intro j _ hju; simp [Pi.single_eq_of_ne hju]
      · intro hh; exact absurd (Finset.mem_univ u) hh
    simp_rw [hq_poly]
    have hd1 : HasDerivAt (fun r : ℝ ↦ quadFormMat K (mkV 0) + 2 * r * K.mulVec (mkV 0) u)
        (2 * K.mulVec (mkV 0) u) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ) |>.mul_const
        (K.mulVec (mkV 0) u)).const_add (quadFormMat K (mkV 0))
    have hd2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * K u u) (2 * s * K u u) s := by
      simpa [pow_one] using (hasDerivAt_pow 2 s).mul_const (K u u)
    refine (hd1.add hd2).congr_deriv ?_
    rw [hKu_s]; ring
  have hderiv_h : ∀ s : ℝ, HasDerivAt h (G (mkV s)) s := by
    intro s
    have hdΨ : HasDerivAt (fun r : ℝ ↦ Ψ (mkV r)) (coordDirDeriv u Ψ (mkV s)) s := by
      have h1 : (fun r : ℝ ↦ Ψ (mkV r)) = fun r ↦ Ψ (mkV 0 + r • Pi.single u 1) :=
        funext hmkV_lin
      rw [h1]
      have hdf : DifferentiableAt ℝ Ψ (mkV 0 + s • Pi.single u 1) :=
        (hΨ_cd.differentiable (by simp)) _
      have h2 := hdf.hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const (Pi.single u (1 : ℝ))).const_add (mkV 0))
      rw [← hmkV_lin s] at h2
      have hdf_s : DifferentiableAt ℝ Ψ (mkV s) := (hΨ_cd.differentiable (by simp)) (mkV s)
      rw [coordDirDeriv_eq_fderiv u hdf_s]
      simpa using h2
    have hdexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(1 / 2) * quadFormMat K (mkV r)))
        (-(K.mulVec (mkV s) u) * Real.exp (-(1 / 2) * quadFormMat K (mkV s))) s :=
      (((hderiv_q s).const_mul (-(1 / 2 : ℝ))).exp).congr_deriv (by ring)
    exact ((hdΨ.mul hdexp).neg).congr_deriv (by dsimp [G]; ring)
  set C₀ : ℝ := 1 + ∑ i : I, (mkV 0 i) ^ 2
  have hC₀_pos : 1 ≤ C₀ := by
    dsimp [C₀]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (mkV 0 i)]
  have hnorm_mkV : ∀ s : ℝ, 1 + (∑ i : I, (mkV s i) ^ 2) = C₀ + s ^ 2 := by
    intro s
    have h0u : mkV 0 u = 0 := by simp [mkV, e, MeasurableEquiv.piEquivPiSubtypeProd]
    rw [hmkV_eq s, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have h0_sum : (∑ i : I, (mkV 0 i) ^ 2) =
        ∑ i ∈ (Finset.univ : Finset I).erase u, (mkV 0 i) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), h0u, sq, mul_zero, zero_add]
    have h1_sum : ∑ i ∈ (Finset.univ : Finset I).erase u,
        (Function.update (mkV 0) u s i) ^ 2 =
        ∑ i ∈ (Finset.univ : Finset I).erase u, (mkV 0 i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [Function.update_self, h1_sum, ← h0_sum]
    dsimp [C₀]; ring
  have hbound_h : ∀ s : ℝ, ‖h s‖ ≤
      B * C₀ ^ k * polyGaussConst c k * Real.exp (-(c / 4) * s ^ 2) := by
    intro s
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := hΨ_bd (mkV s)
    rw [hnorm_mkV s] at h1
    have h2 : C₀ + s ^ 2 ≤ C₀ * (1 + s ^ 2) := by nlinarith [sq_nonneg s]
    have h3 : |Ψ (mkV s)| ≤ (B * C₀ ^ k) * (1 + s ^ 2) ^ k := by
      have hp : (C₀ + s ^ 2) ^ k ≤ (C₀ * (1 + s ^ 2)) ^ k :=
        pow_le_pow_left₀ (by nlinarith [sq_nonneg s]) h2 k
      rw [mul_pow] at hp
      calc |Ψ (mkV s)| ≤ B * (C₀ + s ^ 2) ^ k := h1
        _ ≤ B * (C₀ ^ k * (1 + s ^ 2) ^ k) := mul_le_mul_of_nonneg_left hp hB
        _ = (B * C₀ ^ k) * (1 + s ^ 2) ^ k := by ring
    have hco_s : s ^ 2 ≤ ∑ i : I, (mkV s i) ^ 2 := by
      have hh := Finset.single_le_sum (f := fun i ↦ (mkV s i) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ u)
      rw [hmkV_eq s, Function.update_self] at hh
      exact hh
    have hexp_s : Real.exp (-(1 / 2) * quadFormMat K (mkV s)) ≤
        Real.exp (-(c / 2) * s ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hq := hco (mkV s)
      have hcs : c * s ^ 2 ≤ c * ∑ i, (mkV s i) ^ 2 :=
        mul_le_mul_of_nonneg_left hco_s hc.le
      linarith
    exact poly_mul_weight_le hc (sq_nonneg s) (mul_nonneg hB (pow_nonneg (by linarith) k))
      h3 (Real.exp_pos _).le hexp_s
  have htend_top : Tendsto h atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) atTop atTop := by
      simpa [sq] using Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id
    have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-(c / 4) * s ^ 2)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (hsq.const_mul_atTop_of_neg (by linarith : -(c / 4) < 0))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound_h
      (by simpa using hexp0.const_mul (B * C₀ ^ k * polyGaussConst c k))
  have htend_bot : Tendsto h atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) atBot atTop := by
      have hneg : Tendsto (fun s : ℝ ↦ (-s) ^ 2) atBot atTop :=
        (Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id).comp
          Filter.tendsto_neg_atBot_atTop
      simpa [sq] using hneg
    have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-(c / 4) * s ^ 2)) atBot (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (hsq.const_mul_atTop_of_neg (by linarith : -(c / 4) < 0))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound_h
      (by simpa using hexp0.const_mul (B * C₀ ^ k * polyGaussConst c k))
  have hint_1d : Integrable (fun s : ℝ ↦ G (mkV s)) volume := by
    have hdom_1d : ∀ s : ℝ, ‖G (mkV s)‖ ≤
        ((B * (∑ j, |K u j|) * C₀ ^ (k + 1) * polyGaussConst c (k + 1)) +
          (B' * C₀ ^ k' * polyGaussConst c k')) *
          Real.exp (-(c / 4) * s ^ 2) := by
      intro s
      have hB' : 0 ≤ B' := nonneg_of_polyBound hdΨ_bd
      have hco_s : s ^ 2 ≤ ∑ i : I, (mkV s i) ^ 2 := by
        have hh := Finset.single_le_sum (f := fun i ↦ (mkV s i) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ u)
        rw [hmkV_eq s, Function.update_self] at hh
        exact hh
      have hexp_s : Real.exp (-(1 / 2) * quadFormMat K (mkV s)) ≤
          Real.exp (-(c / 2) * s ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hq := hco (mkV s)
        have hcs : c * s ^ 2 ≤ c * ∑ i, (mkV s i) ^ 2 :=
          mul_le_mul_of_nonneg_left hco_s hc.le
        linarith
      have h2 : C₀ + s ^ 2 ≤ C₀ * (1 + s ^ 2) := by nlinarith [sq_nonneg s]
      have hterm1 : |Ψ (mkV s) * K.mulVec (mkV s) u| *
          Real.exp (-(1 / 2) * quadFormMat K (mkV s)) ≤
          B * (∑ j, |K u j|) * C₀ ^ (k + 1) * polyGaussConst c (k + 1) *
            Real.exp (-(c / 4) * s ^ 2) := by
        have hb1 := hlhs_bd (mkV s)
        rw [hnorm_mkV s] at hb1
        have hp : (C₀ + s ^ 2) ^ (k + 1) ≤ C₀ ^ (k + 1) * (1 + s ^ 2) ^ (k + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by nlinarith [sq_nonneg s]) h2 (k + 1)
        have hb1' : |Ψ (mkV s) * K.mulVec (mkV s) u| ≤
            (B * (∑ j, |K u j|) * C₀ ^ (k + 1)) * (1 + s ^ 2) ^ (k + 1) := by
          calc |Ψ (mkV s) * K.mulVec (mkV s) u|
              ≤ B * (∑ j, |K u j|) * (C₀ + s ^ 2) ^ (k + 1) := hb1
            _ ≤ B * (∑ j, |K u j|) * (C₀ ^ (k + 1) * (1 + s ^ 2) ^ (k + 1)) :=
                mul_le_mul_of_nonneg_left hp (mul_nonneg hB hKM)
            _ = (B * (∑ j, |K u j|) * C₀ ^ (k + 1)) * (1 + s ^ 2) ^ (k + 1) := by ring
        exact poly_mul_weight_le hc (sq_nonneg s)
          (mul_nonneg (mul_nonneg hB hKM) (pow_nonneg (by linarith) _))
          hb1' (Real.exp_pos _).le hexp_s
      have hterm2 : |coordDirDeriv u Ψ (mkV s)| *
          Real.exp (-(1 / 2) * quadFormMat K (mkV s)) ≤
          B' * C₀ ^ k' * polyGaussConst c k' * Real.exp (-(c / 4) * s ^ 2) := by
        have hb2 := hdΨ_bd (mkV s)
        rw [hnorm_mkV s] at hb2
        have hp : (C₀ + s ^ 2) ^ k' ≤ C₀ ^ k' * (1 + s ^ 2) ^ k' := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by nlinarith [sq_nonneg s]) h2 k'
        have hb2' : |coordDirDeriv u Ψ (mkV s)| ≤
            (B' * C₀ ^ k') * (1 + s ^ 2) ^ k' := by
          calc |coordDirDeriv u Ψ (mkV s)| ≤ B' * (C₀ + s ^ 2) ^ k' := hb2
            _ ≤ B' * (C₀ ^ k' * (1 + s ^ 2) ^ k') := mul_le_mul_of_nonneg_left hp hB'
            _ = (B' * C₀ ^ k') * (1 + s ^ 2) ^ k' := by ring
        exact poly_mul_weight_le hc (sq_nonneg s)
          (mul_nonneg hB' (pow_nonneg (by linarith) _))
          hb2' (Real.exp_pos _).le hexp_s
      rw [Real.norm_eq_abs]
      dsimp [G]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have htri : |Ψ (mkV s) * K.mulVec (mkV s) u - coordDirDeriv u Ψ (mkV s)| ≤
          |Ψ (mkV s) * K.mulVec (mkV s) u| + |coordDirDeriv u Ψ (mkV s)| :=
        abs_sub _ _
      have hmul := mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      rw [add_mul] at hmul
      linarith
    have hcont_mkV : Continuous mkV := by
      have h1 : mkV = fun s : ℝ ↦ mkV 0 + s • Pi.single u 1 := funext hmkV_lin
      rw [h1]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hcont_G : Continuous (fun s : ℝ ↦ G (mkV s)) := by
      dsimp [G]
      have hcont_Ku : Continuous (fun v : I → ℝ ↦ K.mulVec v u) :=
        continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
      exact (((hΨ_cd.continuous.mul hcont_Ku).sub
        (contDiff_coordDirDeriv u hΨ_cd).continuous).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_quadFormMat K)))).comp hcont_mkV
    have hexp_1d : Integrable (fun s : ℝ ↦ Real.exp (-(c / 4) * s ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < c / 4)).congr
        (Filter.Eventually.of_forall fun s ↦ by congr 1; ring)
    exact Integrable.mono' (hexp_1d.const_mul _) hcont_G.aestronglyMeasurable
      (Filter.Eventually.of_forall hdom_1d)
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv_h hint_1d htend_bot htend_top
  linarith

end SteinAndDerivatives

/-! ## Section 5. Price–Kahane covariance derivative formula and first covariance peeling step -/

section PriceKahane

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Continuity of `t ↦ (γ t)⁻¹` along any continuous path `γ : ℝ → Matrix I I ℝ` staying in
    `CovBand c_lo c_hi`. -/
theorem continuous_inv_of_covBand_path {c_lo c_hi : ℝ} {γ : ℝ → Matrix I I ℝ}
    (hγ : Continuous γ) (hband : ∀ t : ℝ, CovBand c_lo c_hi (γ t)) :
    Continuous fun t : ℝ ↦ (γ t)⁻¹ := by
  rw [continuous_pi_iff]; intro i
  rw [continuous_pi_iff]; intro j
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨_, hR0, _, hK0⟩ := covBand_inv (hband t₀)
  have hlo_pos : 0 < c_lo := (hband t₀).hlo_pos
  set M : ℝ := ((Fintype.card I : ℝ) + 1) ^ 2 * (c_lo⁻¹) ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  have hcont_entries : Continuous fun t : ℝ ↦ ∑ a : I, ∑ b : I, |(γ t - γ t₀) a b| :=
    continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      ((hγ.matrix_elem a b).sub continuous_const).abs
  have h0 : (∑ a : I, ∑ b : I, |(γ t₀ - γ t₀) a b|) = 0 := by simp
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont_entries t₀ (ε / M) (div_pos hε hM_pos)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  obtain ⟨_, _, hLt, hKt⟩ := covBand_inv (hband t)
  have hdiff_mat : (γ t)⁻¹ - (γ t₀)⁻¹ = -((γ t)⁻¹ * (γ t - γ t₀) * (γ t₀)⁻¹) := by
    have h1 : (γ t)⁻¹ * (γ t - γ t₀) * (γ t₀)⁻¹ = (γ t₀)⁻¹ - (γ t)⁻¹ := by
      rw [Matrix.mul_sub, hLt, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc, hR0,
        Matrix.mul_one]
    rw [h1, neg_sub]
  have hentry_le : |((γ t)⁻¹ - (γ t₀)⁻¹) i j| ≤
      (c_lo⁻¹) ^ 2 * ∑ a : I, ∑ b : I, |(γ t - γ t₀) a b| := by
    rw [hdiff_mat, Matrix.neg_apply, abs_neg, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b : I, |(γ t)⁻¹ * (γ t - γ t₀) i b * (γ t₀)⁻¹ b j|
        ≤ ∑ b : I, (∑ a : I, c_lo⁻¹ * |(γ t - γ t₀) a b|) * c_lo⁻¹ := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, Matrix.mul_apply]
          have hb0 : |(γ t₀)⁻¹ b j| ≤ c_lo⁻¹ := abs_entry_le_of_covBand hK0 b j
          have hsum_a : |∑ a : I, (γ t)⁻¹ i a * (γ t - γ t₀) a b| ≤
              ∑ a : I, c_lo⁻¹ * |(γ t - γ t₀) a b| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_entry_le_of_covBand hKt i a) (abs_nonneg _)
          exact mul_le_mul hsum_a hb0 (abs_nonneg _)
            (Finset.sum_nonneg fun a _ ↦ mul_nonneg (inv_nonneg.mpr hlo_pos.le) (abs_nonneg _))
      _ = (c_lo⁻¹) ^ 2 * ∑ a : I, ∑ b : I, |(γ t - γ t₀) a b| := by
          rw [Finset.sum_comm, Finset.mul_sum]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hlt := hball ht
  rw [Real.dist_eq, h0, sub_zero,
    abs_of_nonneg (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _)] at hlt
  have hcoef : (c_lo⁻¹) ^ 2 ≤ M := by
    dsimp [M]
    have hcard1 : (1 : ℝ) ≤ ((Fintype.card I : ℝ) + 1) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsq_nn : 0 ≤ (c_lo⁻¹) ^ 2 := sq_nonneg _
    nlinarith
  rw [Real.dist_eq]
  calc |((γ t)⁻¹ i j) - ((γ t₀)⁻¹ i j)|
      = |((γ t)⁻¹ - (γ t₀)⁻¹) i j| := rfl
    _ ≤ (c_lo⁻¹) ^ 2 * ∑ a : I, ∑ b : I, |(γ t - γ t₀) a b| := hentry_le
    _ ≤ M * ∑ a : I, ∑ b : I, |(γ t - γ t₀) a b| :=
        mul_le_mul_of_nonneg_right hcoef
          (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Continuity of `t ↦ covExpect (γ t) F` along any continuous path in `CovBand c_lo c_hi`. -/
theorem continuous_covExpect_path {c_lo c_hi : ℝ} {γ : ℝ → Matrix I I ℝ}
    (hγ : Continuous γ) (hband : ∀ t : ℝ, CovBand c_lo c_hi (γ t))
    {F : (I → ℝ) → ℝ} (hF : PolyGrowth F) :
    Continuous fun t : ℝ ↦ covExpect (γ t) F := by
  obtain ⟨hFm, B, k, hB⟩ := hF
  have hchi : 0 < c_hi := lt_of_lt_of_le (hband 0).hlo_pos (hband 0).hle
  have hinv_cont : Continuous fun t : ℝ ↦ (γ t)⁻¹ := continuous_inv_of_covBand_path hγ hband
  have hcoer : ∀ (t : ℝ) (v : I → ℝ),
      c_hi⁻¹ * (∑ i, (v i) ^ 2) ≤ quadFormMat (γ t)⁻¹ v :=
    fun t v ↦ (covBand_inv (hband t)).2.2.2.hlower v
  have hnum : Continuous fun t : ℝ ↦
      ∫ v : I → ℝ, F v * Real.exp (-(1 / 2) * quadFormMat (γ t)⁻¹ v) :=
    continuous_integral_gaussWeight_path (fun t ↦ (γ t)⁻¹) hinv_cont F hFm hB
      (inv_pos.mpr hchi) hcoer
  have hden : Continuous fun t : ℝ ↦ covNorm (γ t) := by
    have h1 := continuous_integral_gaussWeight_path (fun t ↦ (γ t)⁻¹) hinv_cont (fun _ ↦ 1)
      continuous_const.aestronglyMeasurable (B := 1) (k := 0) (fun _ ↦ by simp)
      (inv_pos.mpr hchi) hcoer
    simpa only [covNorm, one_mul] using h1
  exact hnum.div hden fun t ↦ (covNorm_pos (hband t)).ne'

/-- Uniform bound on `|covExpect S F|` over `CovBand c_lo c_hi` for `PolyGrowth F`. -/
theorem abs_covExpect_le_of_polyBound {c_lo c_hi B : ℝ} {k : ℕ} {F : (I → ℝ) → ℝ}
    (hF : ∀ v : I → ℝ, |F v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k)
    {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S) :
    |covExpect S F| ≤
      (B * polyGaussConst c_hi⁻¹ k *
        ∫ v : I → ℝ, Real.exp (-(c_hi⁻¹ / 4) * ∑ i, (v i) ^ 2)) /
      (∫ v : I → ℝ, Real.exp (-(1 / 2) * (c_lo⁻¹ * ∑ i, (v i) ^ 2))) := by
  obtain ⟨_, _, _, hK⟩ := covBand_inv hS
  have hnum_le : |∫ v : I → ℝ, F v * Real.exp (-(1 / 2) * quadFormMat S⁻¹ v)| ≤
      B * polyGaussConst c_hi⁻¹ k *
        ∫ v : I → ℝ, Real.exp (-(c_hi⁻¹ / 4) * ∑ i, (v i) ^ 2) :=
    abs_integral_gaussWeight_le_of_polyBound S⁻¹ F hF hK.hlo_pos hK.hlower
  have hdiag_pos : 0 < ∫ v : I → ℝ, Real.exp (-(1 / 2) * (c_lo⁻¹ * ∑ i, (v i) ^ 2)) := by
    let D : Matrix I I ℝ := Matrix.diagonal fun _ ↦ c_lo⁻¹
    obtain ⟨hdet, _, heq⟩ :=
      gaussian_multidim_integral_eq_det D (Matrix.isHermitian_diagonal _)
        (inv_pos.mpr hS.hlo_pos) (fun v ↦ by rw [quadFormMat_diagonal_const])
    have heq2 : (∫ v : I → ℝ, Real.exp (-(1 / 2) * (c_lo⁻¹ * ∑ i, (v i) ^ 2))) =
        multidimGaussZ D :=
      integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
        dsimp [D]; rw [quadFormMat_diagonal_const])
    rw [heq2, heq]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _) (Real.sqrt_pos.mpr hdet)
  have hden_ge := covNorm_ge_diag hS
  have hnorm_pos := covNorm_pos hS
  unfold covExpect
  rw [abs_div, abs_of_pos hnorm_pos]
  exact div_le_div₀ ((abs_nonneg _).trans hnum_le) hnum_le hdiag_pos hden_ge

/-- Local spectral band stability: if `S₀ + t₀ • Δ ∈ CovBand c_lo c_hi` and `Δ.IsSymm`, then
    `S₀ + t • Δ ∈ CovBand (c_lo / 2) (c_hi + c_lo / 2)` on a ball around `t₀`. -/
theorem covBand_line_nhds {c_lo c_hi t₀ : ℝ} {S₀ Δ : Matrix I I ℝ}
    (hSt₀ : CovBand c_lo c_hi (S₀ + t₀ • Δ)) (hΔ : Δ.IsSymm)
    {t : ℝ} (ht : t ∈ Metric.ball t₀ (c_lo / (2 * ((∑ i, ∑ j, |Δ i j|) + 1)))) :
    CovBand (c_lo / 2) (c_hi + c_lo / 2) (S₀ + t • Δ) := by
  have hsymm : (S₀ + t • Δ).IsSymm := by
    have hS0_symm : S₀.IsSymm := by
      have h : S₀ = (S₀ + t₀ • Δ) - t₀ • Δ := by simp
      rw [h]; exact hSt₀.hsymm.sub (hΔ.smul t₀)
    exact hS0_symm.add (hΔ.smul t)
  set M : ℝ := (∑ i, ∑ j, |Δ i j|) + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (Δ i j)]
  have hdist : |t - t₀| < c_lo / (2 * M) := by
    rwa [Metric.mem_ball, Real.dist_eq] at ht
  have hmul_le : |t - t₀| * (∑ i, ∑ j, |Δ i j|) ≤ c_lo / 2 := by
    have h1 : ∑ i, ∑ j, |Δ i j| ≤ M := by dsimp [M]; linarith
    have h2 : |t - t₀| * (∑ i, ∑ j, |Δ i j|) ≤ (c_lo / (2 * M)) * M :=
      mul_le_mul hdist.le h1
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
        (by have := hSt₀.hlo_pos; positivity)
    have h3 : (c_lo / (2 * M)) * M = c_lo / 2 := by field_simp [hM_pos.ne']
    linarith
  have hshift : S₀ + t • Δ = (S₀ + t₀ • Δ) + (t - t₀) • Δ := by
    ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
  refine ⟨by linarith [hSt₀.hlo_pos], by linarith [hSt₀.hle], hsymm, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hshift, quadFormMat_add_smul]
    have hqΔ : |((t - t₀) * quadFormMat Δ v)| ≤ (c_lo / 2) * ∑ i, (v i) ^ 2 := by
      rw [abs_mul]
      calc |t - t₀| * |quadFormMat Δ v|
          ≤ |t - t₀| * ((∑ i, ∑ j, |Δ i j|) * ∑ i, (v i) ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_quadFormMat_le Δ v) (abs_nonneg _)
        _ = (|t - t₀| * ∑ i, ∑ j, |Δ i j|) * ∑ i, (v i) ^ 2 := by ring
        _ ≤ (c_lo / 2) * ∑ i, (v i) ^ 2 :=
            mul_le_mul_of_nonneg_right hmul_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith [hSt₀.hlower v, (abs_le.mp hqΔ).1]
  · rw [hshift, quadFormMat_add_smul]
    have hqΔ : |((t - t₀) * quadFormMat Δ v)| ≤ (c_lo / 2) * ∑ i, (v i) ^ 2 := by
      rw [abs_mul]
      calc |t - t₀| * |quadFormMat Δ v|
          ≤ |t - t₀| * ((∑ i, ∑ j, |Δ i j|) * ∑ i, (v i) ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_quadFormMat_le Δ v) (abs_nonneg _)
        _ = (|t - t₀| * ∑ i, ∑ j, |Δ i j|) * ∑ i, (v i) ^ 2 := by ring
        _ ≤ (c_lo / 2) * ∑ i, (v i) ^ 2 :=
            mul_le_mul_of_nonneg_right hmul_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith [hSt₀.hupper v, (abs_le.mp hqΔ).2]

/-- Exact derivative of the inverse quadratic form `t ↦ quadFormMat (S₀ + t • Δ)⁻¹ v` at `t₀`. -/
theorem hasDerivAt_quadFormMat_inv_line {c_lo c_hi t₀ : ℝ} {S₀ Δ : Matrix I I ℝ}
    (hSt₀ : CovBand c_lo c_hi (S₀ + t₀ • Δ)) (hΔ : Δ.IsSymm) (v : I → ℝ) :
    HasDerivAt (fun t : ℝ ↦ quadFormMat (S₀ + t • Δ)⁻¹ v)
      (-quadFormMat Δ ((S₀ + t₀ • Δ)⁻¹.mulVec v)) t₀ := by
  set δ₀ : ℝ := c_lo / (2 * ((∑ i, ∑ j, |Δ i j|) + 1))
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    have hlo := hSt₀.hlo_pos
    have hsum : 0 ≤ ∑ i, ∑ j, |Δ i j| :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    positivity
  set K₀ : Matrix I I ℝ := (S₀ + t₀ • Δ)⁻¹
  obtain ⟨_, hR0, hL0, hK0_band⟩ := covBand_inv hSt₀
  have htarget_eq : quadFormMat (K₀ * Δ * K₀) v = quadFormMat Δ (K₀.mulVec v) := by
    rw [quadFormMat_eq_dotProduct_mulVec, quadFormMat_eq_dotProduct_mulVec]
    have hmul : (K₀ * Δ * K₀).mulVec v = K₀.mulVec (Δ.mulVec (K₀.mulVec v)) := by
      rw [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hmul]
    unfold dotProduct Matrix.mulVec
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [isSymm_apply hK0_band.hsymm i j]
    ring
  rw [← htarget_eq, hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set MΔ : ℝ := ∑ i, ∑ j, |Δ i j|
  have hMΔ_nn : 0 ≤ MΔ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  set C₂ : ℝ := (2 / c_lo) ^ 3 * MΔ ^ 2 * ((∑ i, |v i|) ^ 2) + 1
  have hC₂_pos : 0 < C₂ := by
    have := hSt₀.hlo_pos
    positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₀ (div_pos hε hC₂_pos))] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  have hh_δ : t₀ + h ∈ Metric.ball t₀ δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    exact lt_of_lt_of_le hh (min_le_left _ _)
  have hh_ε : |h| < ε / C₂ := lt_of_lt_of_le hh (min_le_right _ _)
  have hSt_band := covBand_line_nhds hSt₀ hΔ hh_δ
  obtain ⟨_, _, hLt, hKt_band⟩ := covBand_inv hSt_band
  set Kt : Matrix I I ℝ := (S₀ + (t₀ + h) • Δ)⁻¹
  have hdiff_S : (S₀ + (t₀ + h) • Δ) - (S₀ + t₀ • Δ) = h • Δ := by
    ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
  have hres1 : K₀ - Kt = h • (Kt * Δ * K₀) := by
    calc K₀ - Kt
        = Kt * ((S₀ + (t₀ + h) • Δ) - (S₀ + t₀ • Δ)) * K₀ := by
          rw [Matrix.mul_sub, hLt, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc, hR0,
            Matrix.mul_one]
      _ = h • (Kt * Δ * K₀) := by
          rw [hdiff_S, Matrix.mul_smul, Matrix.smul_mul]
  have hres2 : Kt - K₀ + h • (K₀ * Δ * K₀) = (h ^ 2) • (Kt * Δ * K₀ * Δ * K₀) := by
    have h1 : Kt - K₀ = -(h • (Kt * Δ * K₀)) := by
      rw [← neg_sub, hres1]
    have h2 : K₀ - Kt = h • (Kt * Δ * K₀) := hres1
    calc Kt - K₀ + h • (K₀ * Δ * K₀)
        = h • ((K₀ - Kt) * Δ * K₀) := by
          rw [h1, ← neg_smul, ← smul_add]
          congr 1
          rw [Matrix.sub_mul, Matrix.sub_mul, neg_add_eq_sub]
      _ = (h ^ 2) • (Kt * Δ * K₀ * Δ * K₀) := by
          rw [h2, Matrix.smul_mul, Matrix.smul_mul, smul_smul, sq]
  have hq_rem : quadFormMat Kt v - quadFormMat K₀ v - h * (-quadFormMat (K₀ * Δ * K₀) v) =
      h ^ 2 * quadFormMat (Kt * Δ * K₀ * Δ * K₀) v := by
    have hlin : quadFormMat (Kt - K₀ + h • (K₀ * Δ * K₀)) v =
        quadFormMat Kt v - quadFormMat K₀ v + h * quadFormMat (K₀ * Δ * K₀) v := by
      have h1 := quadFormMat_add_smul (Kt - K₀) (K₀ * Δ * K₀) h v
      have h2 : quadFormMat (Kt - K₀) v = quadFormMat Kt v - quadFormMat K₀ v := by
        have h3 := quadFormMat_add_smul Kt K₀ (-1) v
        rw [neg_one_smul] at h3
        change quadFormMat (Kt + -K₀) v = _ at h3
        rw [← sub_eq_add_neg] at h3
        linarith
      rw [h2] at h1
      exact h1
    have hrhs : quadFormMat ((h ^ 2) • (Kt * Δ * K₀ * Δ * K₀)) v =
        h ^ 2 * quadFormMat (Kt * Δ * K₀ * Δ * K₀) v := by
      have h1 := quadFormMat_add_smul (0 : Matrix I I ℝ) (Kt * Δ * K₀ * Δ * K₀) (h ^ 2) v
      have hz : quadFormMat (0 : Matrix I I ℝ) v = 0 := by unfold quadFormMat; simp
      rw [zero_add, hz, zero_add] at h1
      exact h1
    have heq := congrArg (fun M ↦ quadFormMat M v) hres2
    rw [hlin, hrhs] at heq
    linarith
  have hentry_Kt : ∀ i j, |Kt i j| ≤ 2 / c_lo := fun i j ↦ by
    have hb := abs_entry_le_of_covBand hKt_band i j
    have he : (c_lo / 2)⁻¹ = 2 / c_lo := inv_div c_lo 2
    rwa [he] at hb
  have hentry_K0 : ∀ i j, |K₀ i j| ≤ 2 / c_lo := fun i j ↦ by
    have hb := abs_entry_le_of_covBand hK0_band i j
    have hlo := hSt₀.hlo_pos
    have hle : c_lo⁻¹ ≤ 2 / c_lo := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by norm_num) hlo.le
    exact hb.trans hle
  have hentry_prod : ∀ i j, |(Kt * Δ * K₀ * Δ * K₀) i j| ≤ (2 / c_lo) ^ 3 * MΔ ^ 2 := by
    intro i j
    have hlo := hSt₀.hlo_pos
    have h1 : ∀ a c, |(Kt * Δ * K₀) a c| ≤ (2 / c_lo) ^ 2 * MΔ := by
      intro a c
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ b, |(Kt * Δ) a b * K₀ b c|
          ≤ ∑ b, (∑ d, (2 / c_lo) * |Δ d b|) * (2 / c_lo) := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            rw [abs_mul, Matrix.mul_apply]
            have hsum_d : |∑ d, Kt a d * Δ d b| ≤ ∑ d, (2 / c_lo) * |Δ d b| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hentry_Kt a d) (abs_nonneg _)
            exact mul_le_mul hsum_d (hentry_K0 b c) (abs_nonneg _)
              (Finset.sum_nonneg fun d _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
        _ = (2 / c_lo) ^ 2 * MΔ := by
            dsimp [MΔ]
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b, |(Kt * Δ * K₀ * Δ) i b * K₀ b j|
        ≤ ∑ b, (∑ d, ((2 / c_lo) ^ 2 * MΔ) * |Δ d b|) * (2 / c_lo) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, Matrix.mul_apply]
          have hsum_d : |∑ d, (Kt * Δ * K₀) i d * Δ d b| ≤
              ∑ d, ((2 / c_lo) ^ 2 * MΔ) * |Δ d b| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (h1 i d) (abs_nonneg _)
          exact mul_le_mul hsum_d (hentry_K0 b j) (abs_nonneg _)
            (Finset.sum_nonneg fun d _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
      _ = (2 / c_lo) ^ 3 * MΔ ^ 2 := by
          dsimp [MΔ]
          rw [sq MΔ]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp_rw [Finset.mul_sum]
          ring
  have hq_prod_le : |quadFormMat (Kt * Δ * K₀ * Δ * K₀) v| ≤
      (2 / c_lo) ^ 3 * MΔ ^ 2 * (∑ i, |v i|) ^ 2 := by
    have hlo := hSt₀.hlo_pos
    unfold quadFormMat
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, v i * (Kt * Δ * K₀ * Δ * K₀) i j * v j|
        ≤ ∑ i, ∑ j, |v i| * ((2 / c_lo) ^ 3 * MΔ ^ 2) * |v j| := by
          refine Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hentry_prod i j) (abs_nonneg _)) (abs_nonneg _)
      _ = (2 / c_lo) ^ 3 * MΔ ^ 2 * (∑ i, |v i|) ^ 2 := by
          rw [sq (∑ i, |v i|)]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  change |quadFormMat Kt v - quadFormMat K₀ v - h * (-quadFormMat (K₀ * Δ * K₀) v)| ≤ ε * |h|
  rw [hq_rem, abs_mul, abs_sq]
  have h1 : |quadFormMat (Kt * Δ * K₀ * Δ * K₀) v| ≤ C₂ := by
    dsimp [C₂]; linarith
  have h2 : |h| * C₂ ≤ ε := by
    have := (lt_div_iff₀ hC₂_pos).mp hh_ε
    linarith
  calc h ^ 2 * |quadFormMat (Kt * Δ * K₀ * Δ * K₀) v|
      = |h| * (|h| * |quadFormMat (Kt * Δ * K₀ * Δ * K₀) v|) := by rw [← abs_sq]; ring
    _ ≤ |h| * (|h| * C₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (abs_nonneg _)
    _ ≤ |h| * ε := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = ε * |h| := mul_comm _ _

/-- **Unnormalized covariance line derivative + double Stein integration by parts:**
    At any `t₀` where `S₀ + t₀ • Δ ∈ CovBand c_lo c_hi` (`Δ.IsSymm`) and `SmoothPolyGrowth Φ`,
    the derivative of `t ↦ ∫ Φ(v) exp (-(1/2) vᵀ (S₀ + t • Δ)⁻¹ v) dv` equals
    `(1/2) ∑_{u,w} Δ_{uw} ∫ (∂_w ∂_u Φ)(v) exp(...) + ((1/2) ∑_{u,w} Δ_{uw} K_{wu}) ∫ Φ(v) exp(...)`. -/
theorem hasDerivAt_unnorm_covIntegral_line {c_lo c_hi t₀ : ℝ} {S₀ Δ : Matrix I I ℝ}
    (hSt₀ : CovBand c_lo c_hi (S₀ + t₀ • Δ)) (hΔ : Δ.IsSymm)
    {Φ : (I → ℝ) → ℝ} (hΦ : SmoothPolyGrowth Φ) :
    let K₀ : Matrix I I ℝ := (S₀ + t₀ • Δ)⁻¹
    HasDerivAt
      (fun t : ℝ ↦ ∫ v : I → ℝ, Φ v * Real.exp (-(1 / 2) * quadFormMat (S₀ + t • Δ)⁻¹ v))
      ((1 / 2) * ∑ u : I, ∑ w : I, Δ u w *
          (∫ v : I → ℝ, coordDirDeriv w (coordDirDeriv u Φ) v *
            Real.exp (-(1 / 2) * quadFormMat K₀ v)) +
        ((1 / 2) * ∑ u : I, ∑ w : I, Δ u w * K₀ w u) *
          (∫ v : I → ℝ, Φ v * Real.exp (-(1 / 2) * quadFormMat K₀ v))) t₀ := by
  intro K₀
  set δ₀ : ℝ := c_lo / (2 * ((∑ i, ∑ j, |Δ i j|) + 1))
  have hlo := hSt₀.hlo_pos
  have hchi : 0 < c_hi := lt_of_lt_of_le hlo hSt₀.hle
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    have hsum : 0 ≤ ∑ i, ∑ j, |Δ i j| :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    positivity
  obtain ⟨B₀, k₀, hB₀⟩ := hΦ.hpoly []
  have hB₀_nn : 0 ≤ B₀ := nonneg_of_polyBound hB₀
  set c_star : ℝ := (c_hi + c_lo / 2)⁻¹
  have hc_star : 0 < c_star := inv_pos.mpr (by positivity)
  set MΔ : ℝ := ∑ i, ∑ j, |Δ i j|
  have hMΔ_nn : 0 ≤ MΔ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  set C_dom : ℝ := (1 / 2) * B₀ * MΔ * ((Fintype.card I : ℝ) * (2 / c_lo)) ^ 2 *
      (Fintype.card I : ℝ)
  let bound : (I → ℝ) → ℝ := fun v ↦
    C_dom * (1 + ∑ i, (v i) ^ 2) ^ (k₀ + 1) * Real.exp (-(1 / 2) * (c_star * ∑ i, (v i) ^ 2))
  have hbound_int : Integrable bound volume := by
    let D_mat : Matrix I I ℝ := Matrix.diagonal fun _ ↦ c_star
    have h := integrable_gaussWeight_of_polyBound D_mat
      (fun v ↦ C_dom * (1 + ∑ i, (v i) ^ 2) ^ (k₀ + 1))
      ((continuous_const.mul ((continuous_const.add
        (continuous_finsetSum _ fun i _ ↦
          (continuous_apply i).pow 2)).pow (k₀ + 1))).aestronglyMeasurable)
      (B := C_dom) (k := k₀ + 1) (fun v ↦ by
        rw [abs_mul, abs_of_nonneg (by dsimp [C_dom]; positivity),
          abs_of_nonneg (pow_nonneg
            (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (v i)]) _)])
      hc_star (fun v ↦ by dsimp [D_mat]; rw [quadFormMat_diagonal_const])
    exact h.congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp [bound, D_mat]; rw [quadFormMat_diagonal_const])
  let F : ℝ → (I → ℝ) → ℝ := fun t v ↦
    Φ v * Real.exp (-(1 / 2) * quadFormMat (S₀ + t • Δ)⁻¹ v)
  let F' : ℝ → (I → ℝ) → ℝ := fun t v ↦
    (1 / 2) * Φ v * quadFormMat Δ ((S₀ + t • Δ)⁻¹.mulVec v) *
      Real.exp (-(1 / 2) * quadFormMat (S₀ + t • Δ)⁻¹ v)
  have hpt_deriv : ∀ v : I → ℝ, ∀ t ∈ Metric.ball t₀ δ₀,
      HasDerivAt (fun s ↦ F s v) (F' t v) t := by
    intro v t ht
    have hband_t := covBand_line_nhds hSt₀ hΔ ht
    have hd_q := hasDerivAt_quadFormMat_inv_line hband_t hΔ v
    have hshift : ∀ s : ℝ, S₀ + t • Δ + (s - t) • Δ = S₀ + s • Δ := by
      intro s; ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    have hd_q' : HasDerivAt (fun s : ℝ ↦ quadFormMat (S₀ + s • Δ)⁻¹ v)
        (-quadFormMat Δ ((S₀ + t • Δ)⁻¹.mulVec v)) t := by
      have h1 := hd_q.comp t ((hasDerivAt_id t).sub_const t |>.const_add t)
      -- simpler: `hd_q` IS ALREADY at `t` because `S₀ + t • Δ` is evaluated at `t`!
      -- Wait: `hasDerivAt_quadFormMat_inv_line` takes `hSt₀ : CovBand ... (S₀ + t • Δ)`!
      exact hasDerivAt_quadFormMat_inv_line hband_t hΔ v
    have hd_exp := ((hd_q'.const_mul (-(1 / 2 : ℝ))).exp).const_mul (Φ v)
    exact hd_exp.congr_deriv (by dsimp [F']; ring)
  have hF'_bound : ∀ v : I → ℝ, ∀ t ∈ Metric.ball t₀ δ₀, ‖F' t v‖ ≤ bound v := by
    intro v t ht
    have hband_t := covBand_line_nhds hSt₀ hΔ ht
    obtain ⟨_, _, _, hKt_band⟩ := covBand_inv hband_t
    set Kt := (S₀ + t • Δ)⁻¹
    have hentry_Kt : ∀ i j, |Kt i j| ≤ 2 / c_lo := fun i j ↦ by
      have hb := abs_entry_le_of_covBand hKt_band i j
      rwa [inv_div c_lo 2] at hb
    have hKv_le : ∀ u : I, |Kt.mulVec v u| ≤
        (Fintype.card I : ℝ) * (2 / c_lo) * Real.sqrt (∑ i, (v i) ^ 2) := by
      intro u
      unfold Matrix.mulVec dotProduct
      calc |∑ j, Kt u j * v j|
          ≤ ∑ j, |Kt u j| * |v j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
        _ ≤ ∑ _j : I, (2 / c_lo) * Real.sqrt (∑ i, (v i) ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hvj : |v j| ≤ Real.sqrt (∑ i, (v i) ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i ↦ (v i) ^ 2)
                (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
            exact mul_le_mul (hentry_Kt u j) hvj (abs_nonneg _) (by positivity)
        _ = (Fintype.card I : ℝ) * (2 / c_lo) * Real.sqrt (∑ i, (v i) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hqΔ_le : |quadFormMat Δ (Kt.mulVec v)| ≤
        MΔ * ((Fintype.card I : ℝ) * (2 / c_lo)) ^ 2 *
          (Fintype.card I : ℝ) * (1 + ∑ i, (v i) ^ 2) := by
      have h1 := abs_quadFormMat_le Δ (Kt.mulVec v)
      have hsum_sq : ∑ u : I, (Kt.mulVec v u) ^ 2 ≤
          (Fintype.card I : ℝ) * (((Fintype.card I : ℝ) * (2 / c_lo)) ^ 2 * ∑ i, (v i) ^ 2) := by
        calc ∑ u : I, (Kt.mulVec v u) ^ 2
            ≤ ∑ _u : I, (((Fintype.card I : ℝ) * (2 / c_lo)) ^ 2 * ∑ i, (v i) ^ 2) := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              rw [← sq_abs]
              have hsq := pow_le_pow_left₀ (abs_nonneg _) (hKv_le u) 2
              rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at hsq
          _ = (Fintype.card I : ℝ) *
              (((Fintype.card I : ℝ) * (2 / c_lo)) ^ 2 * ∑ i, (v i) ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hle1 : ∑ i, (v i) ^ 2 ≤ 1 + ∑ i, (v i) ^ 2 := by linarith
      calc |quadFormMat Δ (Kt.mulVec v)|
          ≤ MΔ * ∑ u, (Kt.mulVec v u) ^ 2 := h1
        _ ≤ MΔ * ((Fintype.card I : ℝ) *
              (((Fintype.card I : ℝ) * (2 / c_lo)) ^ 2 * (1 + ∑ i, (v i) ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (hsum_sq.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)) (Nat.cast_nonneg _))) hMΔ_nn
        _ = MΔ * ((Fintype.card I : ℝ) * (2 / c_lo)) ^ 2 *
              (Fintype.card I : ℝ) * (1 + ∑ i, (v i) ^ 2) := by ring
    have hexp_le : Real.exp (-(1 / 2) * quadFormMat Kt v) ≤
        Real.exp (-(1 / 2) * (c_star * ∑ i, (v i) ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith [hKt_band.hlower v])
    rw [Real.norm_eq_abs]
    dsimp [F', bound, C_dom]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    have h1nn : 0 ≤ 1 + ∑ i, (v i) ^ 2 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (v i)]
    have hprod1 : (1 / 2) * |Φ v| * |quadFormMat Δ (Kt.mulVec v)| ≤
        (1 / 2) * B₀ * MΔ * ((Fintype.card I : ℝ) * (2 / c_lo)) ^ 2 *
          (Fintype.card I : ℝ) * (1 + ∑ i, (v i) ^ 2) ^ (k₀ + 1) := by
      calc (1 / 2) * |Φ v| * |quadFormMat Δ (Kt.mulVec v)|
          ≤ (1 / 2 * (B₀ * (1 + ∑ i, (v i) ^ 2) ^ k₀)) *
              (MΔ * ((Fintype.card I : ℝ) * (2 / c_lo)) ^ 2 *
                (Fintype.card I : ℝ) * (1 + ∑ i, (v i) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hB₀ v) (by norm_num)) hqΔ_le (abs_nonneg _)
              (by positivity)
        _ = (1 / 2) * B₀ * MΔ * ((Fintype.card I : ℝ) * (2 / c_lo)) ^ 2 *
              (Fintype.card I : ℝ) * (1 + ∑ i, (v i) ^ 2) ^ (k₀ + 1) := by ring
    exact mul_le_mul hprod1 hexp_le (Real.exp_pos _).le (by positivity)
  have hF_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t ↦
      (hΦ.hcd.continuous.mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_quadFormMat _)))).aestronglyMeasurable
  have hF_int : Integrable (F t₀) volume := by
    obtain ⟨_, _, _, hK0_band⟩ := covBand_inv hSt₀
    exact integrable_gaussWeight_of_polyBound K₀ Φ hΦ.hcd.continuous.aestronglyMeasurable
      hB₀ hK0_band.hlo_pos hK0_band.hlower
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    have hcont_q : Continuous fun v : I → ℝ ↦ quadFormMat Δ (K₀.mulVec v) :=
      (continuous_quadFormMat Δ).comp
        (continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_apply j))
    exact (((continuous_const.mul hΦ.hcd.continuous).mul hcont_q).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_quadFormMat K₀)))).aestronglyMeasurable
  have hdom_deriv : HasDerivAt (fun t ↦ ∫ v, F t v) (∫ v, F' t₀ v) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hδ₀)
      hF_meas hF_int hF'_meas
      (Filter.Eventually.of_forall fun v ↦ hF'_bound v)
      hbound_int
      (Filter.Eventually.of_forall fun v ↦ hpt_deriv v)).2
  refine hdom_deriv.congr_deriv ?_
  -- Expand `F' t₀ v` as a finite sum over `u, w : I` and apply Stein IBP twice!
  obtain ⟨_, _, _, hK0_band⟩ := covBand_inv hSt₀
  have hexpand : (∫ v : I → ℝ, F' t₀ v) =
      (1 / 2) * ∑ u : I, ∑ w : I, Δ u w *
        ∫ v : I → ℝ, (Φ v * K₀.mulVec v w) * (K₀.mulVec v u) *
          Real.exp (-(1 / 2) * quadFormMat K₀ v) := by
    have hterm_int : ∀ u w : I, Integrable
        (fun v : I → ℝ ↦ Δ u w * ((Φ v * K₀.mulVec v w) * (K₀.mulVec v u) *
          Real.exp (-(1 / 2) * quadFormMat K₀ v))) volume := by
      intro u w
      have hspg_term : SmoothPolyGrowth (fun v : I → ℝ ↦
          Δ u w * ((Φ v * K₀.mulVec v w) * K₀.mulVec v u)) := by
        have hlin : ∀ a : I, SmoothPolyGrowth (fun v : I → ℝ ↦ K₀.mulVec v a) := by
          intro a
          have hcd : ContDiff ℝ ∞ (fun v : I → ℝ ↦ K₀.mulVec v a) :=
            ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ ℝ j)
          refine ⟨hcd, fun L ↦ ?_⟩
          cases L with
          | nil =>
            refine ⟨∑ j, |K₀ a j|, 1, fun v ↦ ?_⟩
            unfold itCoordD Matrix.mulVec dotProduct
            calc |∑ j, K₀ a j * v j|
                ≤ ∑ j, |K₀ a j| * (1 + ∑ i, (v i) ^ 2) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                  rw [abs_mul]
                  have hvj : |v j| ≤ 1 + (v j) ^ 2 := by
                    nlinarith [sq_abs (v j), sq_nonneg (|v j| - 1), abs_nonneg (v j)]
                  have hj : (v j) ^ 2 ≤ ∑ i, (v i) ^ 2 :=
                    Finset.single_le_sum (f := fun i ↦ (v i) ^ 2) (fun i _ ↦ sq_nonneg _)
                      (Finset.mem_univ j)
                  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
              _ = (∑ j, |K₀ a j|) * (1 + ∑ i, (v i) ^ 2) ^ 1 := by
                  rw [pow_one, ← Finset.sum_mul]
          | cons b M =>
            have hconst1 : coordDirDeriv b (fun v : I → ℝ ↦ K₀.mulVec v a) =
                fun _ ↦ K₀ a b := by
              funext v
              have hd : DifferentiableAt ℝ (fun x : I → ℝ ↦ K₀.mulVec x a) v :=
                (hcd.differentiable (by simp)) v
              rw [coordDirDeriv_eq_fderiv b hd]
              have hfd : HasFDerivAt (fun x : I → ℝ ↦ K₀.mulVec x a)
                  (∑ j : I, (K₀ a j) • ContinuousLinearMap.proj (R := ℝ) j) v := by
                unfold Matrix.mulVec dotProduct
                simpa using HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
                  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j).hasFDerivAt.const_mul
                    (K₀ a j))
              rw [hfd.fderiv, ContinuousLinearMap.sum_apply]
              rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hjb; simp [Pi.single_eq_of_ne hjb]
              · intro hh; exact absurd (Finset.mem_univ b) hh
            have hspg_c := smoothPolyGrowth_const (I := I) (K₀ a b)
            obtain ⟨Bc, kc, hBkc⟩ := hspg_c.hpoly M
            refine ⟨Bc, kc, fun v ↦ ?_⟩
            have heq_M : itCoordD (b :: M) (fun x : I → ℝ ↦ K₀.mulVec x a) =
                itCoordD M (fun _ ↦ K₀ a b) := by
              rw [itCoordD_eq_itCoordR_reverse, List.reverse_cons, ← itCoordD_eq_itCoordR_reverse,
                itCoordD_append, itCoordD_cons, itCoordD_nil, hconst1]
            rw [heq_M]
            exact hBkc v
        exact (smoothPolyGrowth_const (Δ u w)).mul
          ((hΦ.mul (hlin w)).mul (hlin u))
      obtain ⟨Bt, kt, hBt⟩ := hspg_term.hpoly []
      exact (integrable_gaussWeight_of_polyBound K₀ _
        hspg_term.hcd.continuous.aestronglyMeasurable hBt
        hK0_band.hlo_pos hK0_band.hlower).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp [itCoordD]; ring)
    have hpt : ∀ v : I → ℝ, F' t₀ v =
        (1 / 2) * ∑ u : I, ∑ w : I,
          Δ u w * ((Φ v * K₀.mulVec v w) * (K₀.mulVec v u) *
            Real.exp (-(1 / 2) * quadFormMat K₀ v)) := by
      intro v
      dsimp [F', K₀]
      unfold quadFormMat
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun w _ ↦ by ring)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      integral_finset_sum _ fun u _ ↦ Integrable.finset_sum _ fun w _ ↦ hterm_int u w]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_finset_sum _ fun w _ ↦ hterm_int u w]
    exact Finset.sum_congr rfl fun w _ ↦ integral_const_mul _ _
  rw [hexpand]
  -- Apply Stein IBP twice to each `(u, w)` integral!
  have hlin_spg : ∀ a : I, SmoothPolyGrowth (fun v : I → ℝ ↦ K₀.mulVec v a) := by
    intro a
    have hcd : ContDiff ℝ ∞ (fun v : I → ℝ ↦ K₀.mulVec v a) :=
      ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ ℝ j)
    have hconst1 : ∀ b : I, coordDirDeriv b (fun v : I → ℝ ↦ K₀.mulVec v a) =
        fun _ ↦ K₀ a b := by
      intro b; funext v
      have hd : DifferentiableAt ℝ (fun x : I → ℝ ↦ K₀.mulVec x a) v :=
        (hcd.differentiable (by simp)) v
      rw [coordDirDeriv_eq_fderiv b hd]
      have hfd : HasFDerivAt (fun x : I → ℝ ↦ K₀.mulVec x a)
          (∑ j : I, (K₀ a j) • ContinuousLinearMap.proj (R := ℝ) j) v := by
        unfold Matrix.mulVec dotProduct
        simpa using HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j).hasFDerivAt.const_mul
            (K₀ a j))
      rw [hfd.fderiv, ContinuousLinearMap.sum_apply, Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [Pi.single_eq_of_ne hjb]
      · intro hh; exact absurd (Finset.mem_univ b) hh
    refine ⟨hcd, fun L ↦ ?_⟩
    cases L with
    | nil =>
      refine ⟨∑ j, |K₀ a j|, 1, fun v ↦ ?_⟩
      unfold itCoordD Matrix.mulVec dotProduct
      calc |∑ j, K₀ a j * v j|
          ≤ ∑ j, |K₀ a j| * (1 + ∑ i, (v i) ^ 2) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul]
            have hvj : |v j| ≤ 1 + (v j) ^ 2 := by
              nlinarith [sq_abs (v j), sq_nonneg (|v j| - 1), abs_nonneg (v j)]
            have hj : (v j) ^ 2 ≤ ∑ i, (v i) ^ 2 :=
              Finset.single_le_sum (f := fun i ↦ (v i) ^ 2) (fun i _ ↦ sq_nonneg _)
                (Finset.mem_univ j)
            exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = (∑ j, |K₀ a j|) * (1 + ∑ i, (v i) ^ 2) ^ 1 := by rw [pow_one, ← Finset.sum_mul]
    | cons b M =>
      obtain ⟨Bc, kc, hBkc⟩ := (smoothPolyGrowth_const (I := I) (K₀ a b)).hpoly M
      refine ⟨Bc, kc, fun v ↦ ?_⟩
      have heq_M : itCoordD (b :: M) (fun x : I → ℝ ↦ K₀.mulVec x a) =
          itCoordD M (fun _ ↦ K₀ a b) := by
        rw [itCoordD_eq_itCoordR_reverse, List.reverse_cons, ← itCoordD_eq_itCoordR_reverse,
          itCoordD_append, itCoordD_cons, itCoordD_nil, hconst1 b]
      rw [heq_M]; exact hBkc v
  have hlin_deriv : ∀ a b : I, ∀ v : I → ℝ,
      coordDirDeriv b (fun x : I → ℝ ↦ K₀.mulVec x a) v = K₀ a b := by
    intro a b v
    have hd : DifferentiableAt ℝ (fun x : I → ℝ ↦ K₀.mulVec x a) v :=
      ((hlin_spg a).hcd.differentiable (by simp)) v
    rw [coordDirDeriv_eq_fderiv b hd]
    have hfd : HasFDerivAt (fun x : I → ℝ ↦ K₀.mulVec x a)
        (∑ j : I, (K₀ a j) • ContinuousLinearMap.proj (R := ℝ) j) v := by
      unfold Matrix.mulVec dotProduct
      simpa using HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j).hasFDerivAt.const_mul
          (K₀ a j))
    rw [hfd.fderiv, ContinuousLinearMap.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [Pi.single_eq_of_ne hjb]
    · intro hh; exact absurd (Finset.mem_univ b) hh
  have hpair_ibp : ∀ u w : I,
      (∫ v : I → ℝ, (Φ v * K₀.mulVec v w) * (K₀.mulVec v u) *
          Real.exp (-(1 / 2) * quadFormMat K₀ v)) =
        (∫ v : I → ℝ, coordDirDeriv w (coordDirDeriv u Φ) v *
          Real.exp (-(1 / 2) * quadFormMat K₀ v)) +
        K₀ w u * ∫ v : I → ℝ, Φ v * Real.exp (-(1 / 2) * quadFormMat K₀ v) := by
    intro u w
    have hΨ1_spg : SmoothPolyGrowth (fun v : I → ℝ ↦ Φ v * K₀.mulVec v w) :=
      hΦ.mul (hlin_spg w)
    obtain ⟨B1, k1, hB1⟩ := hΨ1_spg.hpoly []
    obtain ⟨B1', k1', hB1'⟩ := hΨ1_spg.hpoly [u]
    have hibp1 := stein_gaussian_ibp hK0_band.hsymm hK0_band.hlo_pos hK0_band.hlower u
      hΨ1_spg.hcd hB1 hB1'
    rw [hibp1]
    have hsplit_u : ∀ v : I → ℝ,
        coordDirDeriv u (fun x ↦ Φ x * K₀.mulVec x w) v *
          Real.exp (-(1 / 2) * quadFormMat K₀ v) =
        coordDirDeriv u Φ v * (K₀.mulVec v w) * Real.exp (-(1 / 2) * quadFormMat K₀ v) +
          K₀ w u * (Φ v * Real.exp (-(1 / 2) * quadFormMat K₀ v)) := by
      intro v
      rw [coordDirDeriv_mul u hΦ.hcd (hlin_spg w).hcd v, hlin_deriv w u v]
      ring
    have hdΦ_spg := hΦ.coordDirDeriv u
    obtain ⟨B2, k2, hB2⟩ := hdΦ_spg.hpoly []
    obtain ⟨B2', k2', hB2'⟩ := hdΦ_spg.hpoly [w]
    obtain ⟨B2m, k2m, hB2m⟩ := (hdΦ_spg.mul (hlin_spg w)).hpoly []
    have hint_a : Integrable
        (fun v : I → ℝ ↦ coordDirDeriv u Φ v * (K₀.mulVec v w) *
          Real.exp (-(1 / 2) * quadFormMat K₀ v)) volume :=
      integrable_gaussWeight_of_polyBound K₀ _
        ((hdΦ_spg.mul (hlin_spg w)).hcd.continuous.aestronglyMeasurable) hB2m
        hK0_band.hlo_pos hK0_band.hlower
    have hint_b : Integrable
        (fun v : I → ℝ ↦ K₀ w u * (Φ v * Real.exp (-(1 / 2) * quadFormMat K₀ v))) volume :=
      hF_int.const_mul (K₀ w u)
    rw [integral_congr_ae (Filter.Eventually.of_forall hsplit_u), integral_add hint_a hint_b,
      integral_const_mul]
    have hibp2 := stein_gaussian_ibp hK0_band.hsymm hK0_band.hlo_pos hK0_band.hlower w
      hdΦ_spg.hcd hB2 hB2'
    rw [hibp2]
  simp_rw [hpair_ibp, mul_add, Finset.sum_add_distrib]
  rw [mul_add, ← Finset.sum_mul]
  congr 1
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← mul_assoc]

/-- **Price–Kahane Covariance Derivative Formula (`hasDerivAt_covExpect_line`):**
    At any `t₀` where `S₀ + t₀ • Δ ∈ CovBand c_lo c_hi` (`Δ.IsSymm`) and `SmoothPolyGrowth Φ`,
    `d/dt|_{t = t₀} covExpect (S₀ + t • Δ) Φ =
      (1 / 2) ∑_{u, w} Δ_{u w} covExpect (S₀ + t₀ • Δ) (coordDirDeriv w (coordDirDeriv u Φ))`. -/
theorem hasDerivAt_covExpect_line {c_lo c_hi t₀ : ℝ} {S₀ Δ : Matrix I I ℝ}
    (hSt₀ : CovBand c_lo c_hi (S₀ + t₀ • Δ)) (hΔ : Δ.IsSymm)
    {Φ : (I → ℝ) → ℝ} (hΦ : SmoothPolyGrowth Φ) :
    HasDerivAt (fun t : ℝ ↦ covExpect (S₀ + t • Δ) Φ)
      ((1 / 2) * ∑ u : I, ∑ w : I, Δ u w *
        covExpect (S₀ + t₀ • Δ) (coordDirDeriv w (coordDirDeriv u Φ))) t₀ := by
  have hd_num := hasDerivAt_unnorm_covIntegral_line hSt₀ hΔ hΦ
  have hd_den : HasDerivAt (fun t : ℝ ↦ covNorm (S₀ + t • Δ))
      (((1 / 2) * ∑ u : I, ∑ w : I, Δ u w * (S₀ + t₀ • Δ)⁻¹ w u) *
        covNorm (S₀ + t₀ • Δ)) t₀ := by
    have h1 := hasDerivAt_unnorm_covIntegral_line hSt₀ hΔ (smoothPolyGrowth_const (I := I) 1)
    have h0 : ∀ u w : I,
        coordDirDeriv w (coordDirDeriv u (fun _ : I → ℝ ↦ (1 : ℝ))) = fun _ ↦ 0 := by
      intro u w; rw [coordDirDeriv_const, coordDirDeriv_const]
    simpa only [covNorm, one_mul, h0, zero_mul, integral_zero, mul_zero,
      Finset.sum_const_zero, zero_add] using h1
  have hden_ne : covNorm (S₀ + t₀ • Δ) ≠ 0 := (covNorm_pos hSt₀).ne'
  have hd_quot := hd_num.div hd_den hden_ne
  unfold covExpect
  refine hd_quot.congr_deriv ?_
  set Z := covNorm (S₀ + t₀ • Δ)
  set N := ∫ v : I → ℝ, Φ v * Real.exp (-(1 / 2) * quadFormMat (S₀ + t₀ • Δ)⁻¹ v)
  set T := (1 / 2) * ∑ u : I, ∑ w : I, Δ u w * (S₀ + t₀ • Δ)⁻¹ w u
  set D := (1 / 2) * ∑ u : I, ∑ w : I, Δ u w *
    (∫ v : I → ℝ, coordDirDeriv w (coordDirDeriv u Φ) v *
      Real.exp (-(1 / 2) * quadFormMat (S₀ + t₀ • Δ)⁻¹ v))
  have halg : ((D + T * N) * Z - N * (T * Z)) / Z ^ 2 = D / Z := by
    field_simp [hden_ne]; ring
  change ((D + T * N) * Z - N * (T * Z)) / Z ^ 2 = _
  rw [halg]
  dsimp [D, Z]
  rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  unfold covExpect
  rw [div_eq_mul_inv, mul_assoc]

/-- **Single-Step Massive-Covariance Peeling (`covExpect_first_peeling_step`):**
    For `K ∈ CovBand c_lo c_hi`, coordinate subset `U : Finset I`, and smooth factors `Φ, Ψ` of
    polynomial growth with `DepOn Φ U` and `DepOn Ψ Uᶜ`:
    `covExpect K (Φ * Ψ) = covExpect K Φ * covExpect K Ψ +
      ∑_{u ∈ U} ∑_{w ∈ Uᶜ} K_{u w} ∫_{0}^{1} covExpect (scaleCross U t K) (∂_u Φ * ∂_w Ψ) dt`. -/
theorem covExpect_first_peeling_step {c_lo c_hi : ℝ} {K : Matrix I I ℝ}
    (hK : CovBand c_lo c_hi K) (U : Finset I)
    {Φ Ψ : (I → ℝ) → ℝ} (hΦ_spg : SmoothPolyGrowth Φ) (hΨ_spg : SmoothPolyGrowth Ψ)
    (hΦ : DepOn Φ U) (hΨ : DepOn Ψ Uᶜ) :
    covExpect K (fun v ↦ Φ v * Ψ v) =
      covExpect K Φ * covExpect K Ψ +
        ∑ u ∈ U, ∑ w ∈ Uᶜ, K u w * ∫ t in (0 : ℝ)..1,
          covExpect (scaleCross U (clamp01 t) K)
            (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v) := by
  let K₀ : Matrix I I ℝ := scaleCross U 0 K
  let Δ : Matrix I I ℝ := K - K₀
  have hline : ∀ t : ℝ, K₀ + t • Δ = scaleCross U t K := by
    intro t; ext i j
    simp only [K₀, Δ, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, scaleCross,
      smul_eq_mul]
    by_cases hij : (i ∈ U ↔ j ∈ U)
    · rw [if_pos hij]; ring
    · rw [if_neg hij]; ring
  have hΔ_symm : Δ.IsSymm := hK.hsymm.sub (covBand_scaleCross U le_rfl zero_le_one hK).hsymm
  have hΔ_same : ∀ i j : I, (i ∈ U ↔ j ∈ U) → Δ i j = 0 := by
    intro i j hij
    simp [Δ, K₀, scaleCross, if_pos hij]
  have hΔ_cross : ∀ i j : I, ¬ (i ∈ U ↔ j ∈ U) → Δ i j = K i j := by
    intro i j hij
    simp [Δ, K₀, scaleCross, if_neg hij]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ covExpect (K₀ + s • Δ) (fun v ↦ Φ v * Ψ v))
        (∑ u ∈ U, ∑ w ∈ Uᶜ, K u w *
          covExpect (K₀ + t • Δ) (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hband_t : CovBand c_lo c_hi (K₀ + t • Δ) := by
      rw [hline t]; exact covBand_scaleCross U ht.1 ht.2 hK
    have hpk := hasDerivAt_covExpect_line hband_t hΔ_symm (hΦ_spg.mul hΨ_spg)
    refine hpk.congr_deriv ?_
    have hdisj : Disjoint U Uᶜ := disjoint_compl_right
    rw [← Finset.sum_add_sum_compl U]
    have hUU : ∑ u ∈ U, ∑ w : I, Δ u w *
        covExpect (K₀ + t • Δ)
          (coordDirDeriv w (coordDirDeriv u (fun v ↦ Φ v * Ψ v))) =
        ∑ u ∈ U, ∑ w ∈ Uᶜ, K u w *
          covExpect (K₀ + t • Δ) (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.sum_add_sum_compl U]
      have hz : ∑ w ∈ U, Δ u w *
          covExpect (K₀ + t • Δ)
            (coordDirDeriv w (coordDirDeriv u (fun v ↦ Φ v * Ψ v))) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          rw [hΔ_same u w ⟨fun _ ↦ hw, fun _ ↦ hu⟩, zero_mul]
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwU : w ∉ U := Finset.mem_compl.mp hw
      rw [hΔ_cross u w (fun h ↦ hwU (h.mp hu))]
      have hmul_d := (coordDirDeriv_mul_of_disjoint hdisj hu hw hΦ_spg.hcd hΨ_spg.hcd hΦ hΨ).1
      rw [show coordDirDeriv w (coordDirDeriv u (fun v ↦ Φ v * Ψ v)) =
        fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v from funext hmul_d]
    have hUcU : ∑ w ∈ Uᶜ, ∑ u : I, Δ w u *
        covExpect (K₀ + t • Δ)
          (coordDirDeriv u (coordDirDeriv w (fun v ↦ Φ v * Ψ v))) =
        ∑ u ∈ U, ∑ w ∈ Uᶜ, K u w *
          covExpect (K₀ + t • Δ) (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v) := by
      have h1 : ∀ w ∈ Uᶜ, ∑ u : I, Δ w u *
          covExpect (K₀ + t • Δ)
            (coordDirDeriv u (coordDirDeriv w (fun v ↦ Φ v * Ψ v))) =
          ∑ u ∈ U, K u w *
            covExpect (K₀ + t • Δ) (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v) := by
        intro w hw
        have hwU : w ∉ U := Finset.mem_compl.mp hw
        rw [← Finset.sum_add_sum_compl U]
        have hz : ∑ u ∈ Uᶜ, Δ w u *
            covExpect (K₀ + t • Δ)
              (coordDirDeriv u (coordDirDeriv w (fun v ↦ Φ v * Ψ v))) = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            have huU : u ∉ U := Finset.mem_compl.mp hu
            rw [hΔ_same w u ⟨fun h ↦ absurd h hwU, fun h ↦ absurd h huU⟩, zero_mul]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [hΔ_cross w u (fun h ↦ hwU (h.mpr hu)), isSymm_apply hK.hsymm w u]
        have hmul_d := (coordDirDeriv_mul_of_disjoint hdisj hu hw hΦ_spg.hcd hΨ_spg.hcd hΦ hΨ).2
        rw [show coordDirDeriv u (coordDirDeriv w (fun v ↦ Φ v * Ψ v)) =
          fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v from funext hmul_d]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hUU, hUcU]
    ring
  have hcont_term : ∀ (u w : I), Continuous fun t : ℝ ↦
      covExpect (scaleCross U (clamp01 t) K)
        (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v) := by
    intro u w
    exact continuous_covExpect_path
      (continuous_scaleCross_path U continuous_const continuous_clamp01)
      (fun t ↦ covBand_scaleCross U (clamp01_nonneg t) (clamp01_le_one t) hK)
      ((hΦ_spg.coordDirDeriv u).mul (hΨ_spg.coordDirDeriv w)).toPolyGrowth
  have hcont_sum : Continuous fun t : ℝ ↦
      ∑ u ∈ U, ∑ w ∈ Uᶜ, K u w *
        covExpect (scaleCross U (clamp01 t) K)
          (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v) :=
    continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun w _ ↦
      continuous_const.mul (hcont_term u w)
  have hint_on : IntervalIntegrable
      (fun t : ℝ ↦ ∑ u ∈ U, ∑ w ∈ Uᶜ, K u w *
        covExpect (K₀ + t • Δ) (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v))
      volume 0 1 := by
    refine (hcont_sum.intervalIntegrable 0 1).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hline t, clamp01_of_mem ht.1.le ht.2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_on
  have hend1 : K₀ + (1 : ℝ) • Δ = K := by dsimp [Δ]; simp
  have hend0 : K₀ + (0 : ℝ) • Δ = scaleCross U 0 K := by dsimp [K₀]; simp
  rw [hend1, hend0] at hftc
  have hsplit0 : covExpect (scaleCross U 0 K) (fun v ↦ Φ v * Ψ v) =
      covExpect K Φ * covExpect K Ψ := by
    have hblk0 : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → scaleCross U 0 K i j = 0 := by
      intro i j hij
      rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simp [scaleCross, hi, hj]
      · simp [scaleCross, hi, hj]
    have hband0 := covBand_scaleCross U le_rfl zero_le_one hK
    rw [covExpect_block_split hband0 U hblk0 hΦ hΨ,
      covExpect_congr_matrix hband0 hK U hΦ
        (fun i hi j hj ↦ scaleCross_same U 0 K ⟨fun _ ↦ hj, fun _ ↦ hi⟩),
      covExpect_congr_matrix hband0 hK Uᶜ hΨ
        (fun i hi j hj ↦ scaleCross_same U 0 K
          ⟨fun h ↦ absurd h (Finset.mem_compl.mp hi),
           fun h ↦ absurd h (Finset.mem_compl.mp hj)⟩)]
  rw [hsplit0] at hftc
  have hint_eq : (∫ t in (0 : ℝ)..1, ∑ u ∈ U, ∑ w ∈ Uᶜ, K u w *
      covExpect (K₀ + t • Δ) (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v)) =
      ∑ u ∈ U, ∑ w ∈ Uᶜ, K u w * ∫ t in (0 : ℝ)..1,
        covExpect (scaleCross U (clamp01 t) K)
          (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v) := by
    have h1 : (∫ t in (0 : ℝ)..1, ∑ u ∈ U, ∑ w ∈ Uᶜ, K u w *
        covExpect (K₀ + t • Δ) (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v)) =
        ∫ t in (0 : ℝ)..1, ∑ u ∈ U, ∑ w ∈ Uᶜ, K u w *
          covExpect (scaleCross U (clamp01 t) K)
            (fun v ↦ coordDirDeriv u Φ v * coordDirDeriv w Ψ v) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hline t, clamp01_of_mem ht.1 ht.2]
    rw [h1, intervalIntegral.integral_finsetSum fun u _ ↦
      (continuous_finsetSum _ fun w _ ↦ continuous_const.mul (hcont_term u w)).intervalIntegrable
        0 1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun w _ ↦
      (continuous_const.mul (hcont_term u w)).intervalIntegrable 0 1]
    exact Finset.sum_congr rfl fun w _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hint_eq] at hftc
  linarith

end PriceKahane

/-! ## Section 6. All-depth massive-covariance cluster peeling and hard-core polymer sum -/

section AllDepthCovariancePeeling

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [DecidableEq V]

/-- Smooth block-localized factors of polynomial growth in all iterated coordinate derivatives. -/
structure SmoothBlockFactors (blk : I → V) (g : V → (I → ℝ) → ℝ) : Prop where
  hdep : ∀ b : V, DepOn (g b) (coords blk {b})
  hspg : ∀ b : V, SmoothPolyGrowth (g b)

/-- Massive-covariance partition function `covPartFn blk g S T = covExpect S (∏_{b ∈ T} g b)`.
    By `covExpect_marginal_eq`, this already depends only on `S` restricted to `coords blk T`. -/
def covPartFn (blk : I → V) (g : V → (I → ℝ) → ℝ) (S : Matrix I I ℝ) (T : Finset V) : ℝ :=
  covExpect S (fun v ↦ ∏ b ∈ T, g b v)

theorem covPartFn_empty {c_lo c_hi : ℝ} (blk : I → V) (g : V → (I → ℝ) → ℝ)
    {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S) :
    covPartFn blk g S ∅ = 1 := by
  unfold covPartFn
  simpa using covExpect_const hS 1

/-- Link derivative factor `(∂_u F)(v) * (∂_w (g b))(v)` joining coordinate `u` of the active
    cluster to coordinate `w` of the newly recruited block `b`. -/
def covPairFactor (F : (I → ℝ) → ℝ) (g : V → (I → ℝ) → ℝ) (b : V) (u w : I) : (I → ℝ) → ℝ :=
  fun v ↦ coordDirDeriv u F v * coordDirDeriv w (g b) v

theorem depOn_covPairFactor (blk : I → V) {F : (I → ℝ) → ℝ} {g : V → (I → ℝ) → ℝ}
    {X : Finset V} {b : V} (u w : I) (hF : DepOn F (coords blk X))
    (hgb : DepOn (g b) (coords blk {b})) :
    DepOn (covPairFactor F g b u w) (coords blk (insert b X)) := by
  have h1 : DepOn (coordDirDeriv u F) (coords blk (insert b X)) :=
    (depOn_coordDirDeriv_of_mem hF).mono
      (coords_mono blk (Finset.subset_insert b X))
  have h2 : DepOn (coordDirDeriv w (g b)) (coords blk (insert b X)) :=
    (depOn_coordDirDeriv_of_mem hgb).mono
      (coords_mono blk (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self b X)))
  intro v v' hvv'
  unfold covPairFactor
  rw [h1 v v' hvv', h2 v v' hvv']

theorem smoothPolyGrowth_covPairFactor {F : (I → ℝ) → ℝ} {g : V → (I → ℝ) → ℝ}
    (hF : SmoothPolyGrowth F) (hgb : SmoothPolyGrowth (g b)) {b : V} (u w : I) :
    SmoothPolyGrowth (covPairFactor F g b u w) :=
  (hF.coordDirDeriv u).mul (hgb.coordDirDeriv w)

/-- **Recursive massive-covariance cluster activity `covAct blk g n X F K Y`:**
    at `Y = ∅` stops at `covExpect K F`; for `Y ≠ ∅` at depth `n + 1`, sums `+K u w` across
    links `(u, w)` from `X` to `b ∈ Y` integrated over `t ∈ [0, 1]` along
    `scaleCross (coords blk X) (clamp01 t) K`. -/
def covAct (blk : I → V) (g : V → (I → ℝ) → ℝ) :
    ℕ → Finset V → ((I → ℝ) → ℝ) → Matrix I I ℝ → Finset V → ℝ
  | 0, _, F, K, Y =>
      if Y = ∅ then covExpect K F else 0
  | n + 1, X, F, K, Y =>
      if Y = ∅ then covExpect K F
      else ∑ b ∈ Y, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        K u w * ∫ t in (0 : ℝ)..1,
          covAct blk g n (insert b X) (covPairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) (Y.erase b)

theorem covAct_zero_empty (blk : I → V) (g : V → (I → ℝ) → ℝ) (X : Finset V)
    (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ) :
    covAct blk g 0 X F K ∅ = covExpect K F := rfl

theorem covAct_succ_empty (blk : I → V) (g : V → (I → ℝ) → ℝ) (n : ℕ) (X : Finset V)
    (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ) :
    covAct blk g (n + 1) X F K ∅ = covExpect K F := rfl

theorem covAct_empty (blk : I → V) (g : V → (I → ℝ) → ℝ) (n : ℕ) (X : Finset V)
    (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ) :
    covAct blk g n X F K ∅ = covExpect K F := by
  cases n <;> rfl

theorem covAct_succ_of_ne {blk : I → V} {g : V → (I → ℝ) → ℝ} {n : ℕ} {X : Finset V}
    {F : (I → ℝ) → ℝ} {K : Matrix I I ℝ} {Y : Finset V} (hY : Y ≠ ∅) :
    covAct blk g (n + 1) X F K Y =
      ∑ b ∈ Y, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        K u w * ∫ t in (0 : ℝ)..1,
          covAct blk g n (insert b X) (covPairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) (Y.erase b) := by
  unfold covAct
  exact if_neg hY

/-- Depth stabilization: `covAct blk g n X F K Y` is independent of `n` once `Y.card ≤ n`. -/
theorem covAct_eq_of_card_le (blk : I → V) (g : V → (I → ℝ) → ℝ) :
    ∀ {k : ℕ} {Y : Finset V}, Y.card = k →
      ∀ {n₁ n₂ : ℕ}, k ≤ n₁ → k ≤ n₂ →
        ∀ (X : Finset V) (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ),
          covAct blk g n₁ X F K Y = covAct blk g n₂ X F K Y := by
  intro k
  induction k with
  | zero =>
    intro Y hY n₁ n₂ _ _ X F K
    rw [Finset.card_eq_zero.mp hY, covAct_empty, covAct_empty]
  | succ k ih =>
    intro Y hY n₁ n₂ hn₁ hn₂ X F K
    have hYne : Y ≠ ∅ := by
      intro h0; rw [h0, Finset.card_empty] at hY; omega
    cases n₁ with
    | zero => omega
    | succ m₁ =>
      cases n₂ with
      | zero => omega
      | succ m₂ =>
        rw [covAct_succ_of_ne hYne, covAct_succ_of_ne hYne]
        refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun u _ ↦
          Finset.sum_congr rfl fun w _ ↦ ?_
        congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hcard_er : (Y.erase b).card = k := by
          rw [Finset.card_erase_of_mem hb, hY]; omega
        exact ih hcard_er (by omega) (by omega) _ _ _

/-- **Boundedness and continuity of `covAct` across `CovBand c_lo c_hi`.** -/
theorem covAct_bound_and_continuous (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : SmoothBlockFactors blk g) (c_lo c_hi : ℝ) :
    ∀ (n : ℕ) (X : Finset V) (F : (I → ℝ) → ℝ) (Y : Finset V), SmoothPolyGrowth F →
      (∃ C : ℝ, ∀ K : Matrix I I ℝ, CovBand c_lo c_hi K → |covAct blk g n X F K Y| ≤ C) ∧
      (∀ γ : ℝ → Matrix I I ℝ, Continuous γ → (∀ t, CovBand c_lo c_hi (γ t)) →
        Continuous fun t : ℝ ↦ covAct blk g n X F (γ t) Y) := by
  intro n
  induction n with
  | zero =>
    intro X F Y hF
    by_cases hY : Y = ∅
    · subst hY
      obtain ⟨B, k, hBk⟩ := hF.hpoly []
      refine ⟨⟨(B * polyGaussConst c_hi⁻¹ k *
          ∫ v : I → ℝ, Real.exp (-(c_hi⁻¹ / 4) * ∑ i, (v i) ^ 2)) /
          (∫ v : I → ℝ, Real.exp (-(1 / 2) * (c_lo⁻¹ * ∑ i, (v i) ^ 2))),
        fun K hK ↦ ?_⟩, fun γ hγ hband ↦ ?_⟩
      · rw [covAct_zero_empty]
        exact abs_covExpect_le_of_polyBound hBk hK
      · simp only [covAct_zero_empty]
        exact continuous_covExpect_path hγ hband hF.toPolyGrowth
    · refine ⟨⟨0, fun K _ ↦ by simp [covAct, hY]⟩, fun _ _ _ ↦ by
        simpa [covAct, hY] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))⟩
  | succ n ih =>
    intro X F Y hF
    by_cases hY : Y = ∅
    · subst hY
      obtain ⟨B, k, hBk⟩ := hF.hpoly []
      refine ⟨⟨(B * polyGaussConst c_hi⁻¹ k *
          ∫ v : I → ℝ, Real.exp (-(c_hi⁻¹ / 4) * ∑ i, (v i) ^ 2)) /
          (∫ v : I → ℝ, Real.exp (-(1 / 2) * (c_lo⁻¹ * ∑ i, (v i) ^ 2))),
        fun K hK ↦ ?_⟩, fun γ hγ hband ↦ ?_⟩
      · rw [covAct_succ_empty]
        exact abs_covExpect_le_of_polyBound hBk hK
      · simp only [covAct_succ_empty]
        exact continuous_covExpect_path hγ hband hF.toPolyGrowth
    · have IH := fun (b : V) (u w : I) ↦
        ih (insert b X) (covPairFactor F g b u w) (Y.erase b)
          (smoothPolyGrowth_covPairFactor hF (hg.hspg b) u w)
      choose Cf hCf using fun b u w ↦ (IH b u w).1
      have hcont := fun b u w ↦ (IH b u w).2
      refine ⟨⟨∑ b ∈ Y, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, (|c_hi| + 1) * |Cf b u w|,
        fun K hK ↦ ?_⟩, fun γ hγ hband ↦ ?_⟩
      · rw [covAct_succ_of_ne hY]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
        rw [abs_mul]
        have hKuw : |K u w| ≤ |c_hi| + 1 :=
          (abs_entry_le_of_covBand hK u w).trans (by linarith [le_abs_self c_hi])
        have h1 : |∫ t in (0 : ℝ)..1, covAct blk g n (insert b X) (covPairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) (Y.erase b)| ≤ |Cf b u w| := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
            (b := 1) (C := |Cf b u w|)
            (f := fun t ↦ covAct blk g n (insert b X) (covPairFactor F g b u w)
              (scaleCross (coords blk X) (clamp01 t) K) (Y.erase b))
            (fun t _ ↦ by
              rw [Real.norm_eq_abs]
              exact (hCf b u w _
                (covBand_scaleCross (coords blk X) (clamp01_nonneg t) (clamp01_le_one t)
                  hK)).trans (le_abs_self _))
          have e : |Cf b u w| * |(1 : ℝ) - 0| = |Cf b u w| := by
            rw [sub_zero, abs_one, mul_one]
          rw [e, Real.norm_eq_abs] at h
          exact h
        exact mul_le_mul hKuw h1 (abs_nonneg _) (by positivity)
      · simp only [covAct_succ_of_ne hY]
        refine continuous_finsetSum _ fun b _ ↦ continuous_finsetSum _ fun u _ ↦
          continuous_finsetSum _ fun w _ ↦ ?_
        refine (hγ.matrix_elem u w).mul ?_
        refine intervalIntegral.continuous_of_dominated_interval
          (bound := fun _ ↦ |Cf b u w|) ?_ ?_ ?_ ?_
        · intro t'
          exact (hcont b u w (fun s ↦ scaleCross (coords blk X) (clamp01 s) (γ t'))
            (continuous_scaleCross_path _ continuous_const continuous_clamp01)
            (fun s ↦ covBand_scaleCross _ (clamp01_nonneg s) (clamp01_le_one s)
              (hband t'))).aestronglyMeasurable
        · intro t'
          refine Filter.Eventually.of_forall fun s _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact (hCf b u w _
            (covBand_scaleCross _ (clamp01_nonneg s) (clamp01_le_one s)
              (hband t'))).trans (le_abs_self _)
        · exact intervalIntegrable_const
        · refine Filter.Eventually.of_forall fun s _ ↦ ?_
          exact hcont b u w (fun t' ↦ scaleCross (coords blk X) (clamp01 s) (γ t'))
            (continuous_scaleCross_path _ hγ continuous_const)
            (fun t' ↦ covBand_scaleCross _ (clamp01_nonneg s) (clamp01_le_one s)
              (hband t'))

/-- Marginal matrix congruence for `covAct`: `covAct blk g n X F K Y` depends only on the
    entries of `K` on `coords blk (X ∪ Y) × coords blk (X ∪ Y)`. -/
theorem covAct_congr_matrix {c_lo₁ c_hi₁ c_lo₂ c_hi₂ : ℝ} (blk : I → V)
    (g : V → (I → ℝ) → ℝ) (hg : ∀ b : V, DepOn (g b) (coords blk {b})) :
    ∀ (n : ℕ) (X : Finset V) (F : (I → ℝ) → ℝ) (K₁ K₂ : Matrix I I ℝ) (Y : Finset V),
      DepOn F (coords blk X) →
      CovBand c_lo₁ c_hi₁ K₁ → CovBand c_lo₂ c_hi₂ K₂ →
      (∀ i j, blk i ∈ X ∪ Y → blk j ∈ X ∪ Y → K₁ i j = K₂ i j) →
      covAct blk g n X F K₁ Y = covAct blk g n X F K₂ Y := by
  intro n
  induction n with
  | zero =>
    intro X F K₁ K₂ Y hF hK₁ hK₂ heq
    by_cases hY : Y = ∅
    · subst hY
      rw [covAct_zero_empty, covAct_zero_empty]
      exact covExpect_congr_matrix hK₁ hK₂ (coords blk X) hF fun i hi j hj ↦
        heq i j (Finset.mem_union_left _ (mem_coords.mp hi))
          (Finset.mem_union_left _ (mem_coords.mp hj))
    · simp [covAct, hY]
  | succ n ih =>
    intro X F K₁ K₂ Y hF hK₁ hK₂ heq
    by_cases hY : Y = ∅
    · subst hY
      rw [covAct_succ_empty, covAct_succ_empty]
      exact covExpect_congr_matrix hK₁ hK₂ (coords blk X) hF fun i hi j hj ↦
        heq i j (Finset.mem_union_left _ (mem_coords.mp hi))
          (Finset.mem_union_left _ (mem_coords.mp hj))
    · rw [covAct_succ_of_ne hY, covAct_succ_of_ne hY]
      refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun u hu ↦
        Finset.sum_congr rfl fun w hw ↦ ?_
      have huX : blk u ∈ X := mem_coords.mp hu
      have hwY : blk w ∈ Y := by
        rw [Finset.mem_singleton.mp (mem_coords.mp hw)]; exact hb
      rw [heq u w (Finset.mem_union_left _ huX) (Finset.mem_union_right _ hwY)]
      congr 1
      have hsub : insert b X ∪ Y.erase b ⊆ X ∪ Y := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h1
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact Finset.mem_union_right _ hb
          · exact Finset.mem_union_left _ h2
        · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h1)
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      refine ih (insert b X) (covPairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K₁)
        (scaleCross (coords blk X) (clamp01 t) K₂)
        (Y.erase b) (depOn_covPairFactor blk u w hF (hg b))
        (covBand_scaleCross _ (clamp01_nonneg t) (clamp01_le_one t) hK₁)
        (covBand_scaleCross _ (clamp01_nonneg t) (clamp01_le_one t) hK₂) fun i j hi hj ↦ ?_
      have h12 := heq i j (hsub hi) (hsub hj)
      by_cases hs : (i ∈ coords blk X ↔ j ∈ coords blk X)
      · rw [scaleCross_same _ _ _ hs, scaleCross_same _ _ _ hs, h12]
      · rw [scaleCross_cross _ _ _ hs, scaleCross_cross _ _ _ hs, h12]

/-- **ALL-DEPTH MASSIVE-COVARIANCE CLUSTER PEELING IDENTITY (`covPeeling_identity`):**
    For every depth `n`, active cluster `X`, remaining block set `R` (`Disjoint X R`,
    `R.card ≤ n`), smooth factor `F` (`DepOn F (coords blk X)`), and covariance matrix
    `K ∈ CovBand c_lo c_hi` agreeing with `S ∈ CovBand c_lo c_hi` outside `coords blk X`:
    `covExpect K (F * ∏_{b ∈ R} g b) = ∑_{Y ⊆ R} covAct blk g n X F K Y * covPartFn blk g S (R \ Y)`. -/
theorem covPeeling_identity {c_lo c_hi : ℝ} (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : SmoothBlockFactors blk g) {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S) :
    ∀ (n : ℕ) (X R : Finset V), Disjoint X R → R.card ≤ n →
      ∀ (F : (I → ℝ) → ℝ), DepOn F (coords blk X) → SmoothPolyGrowth F →
        ∀ {K : Matrix I I ℝ}, CovBand c_lo c_hi K →
          (∀ i j, blk i ∉ X → blk j ∉ X → K i j = S i j) →
          covExpect K (fun v ↦ F v * ∏ b ∈ R, g b v) =
            ∑ Y ∈ R.powerset, covAct blk g n X F K Y * covPartFn blk g S (R \ Y) := by
  intro n
  induction n with
  | zero =>
    intro X R _ hR0 F _ _ K hK _
    have hR : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR0)
    subst hR
    simp [Finset.powerset_empty, covAct_zero_empty, covPartFn_empty blk g hS]
  | succ n ih =>
    intro X R hXR hRn F hF_dep hF_spg K hK hKS
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · simp [Finset.powerset_empty, covAct_succ_empty, covPartFn_empty blk g hS]
    · have hR_dep : DepOn (fun v ↦ ∏ b ∈ R, g b v) (coords blk X)ᶜ := by
        refine (DepOn.finset_prod R g fun b hb ↦
          (hg.hdep b).mono (fun i hi ↦ mem_coords.mpr
            ((Finset.mem_singleton.mp (mem_coords.mp hi)) ▸ hb))).mono ?_
        intro i hi
        exact Finset.mem_compl.mpr fun hiX ↦
          Finset.disjoint_left.mp hXR (mem_coords.mp hiX) (mem_coords.mp hi)
      have hR_spg : SmoothPolyGrowth (fun v ↦ ∏ b ∈ R, g b v) :=
        SmoothPolyGrowth.finset_prod R g fun b _ ↦ hg.hspg b
      have hstep := covExpect_first_peeling_step hK (coords blk X) hF_spg hR_spg hF_dep hR_dep
      have hrest_eq : covExpect K (fun v ↦ ∏ b ∈ R, g b v) = covPartFn blk g S R := by
        unfold covPartFn
        have hdepR : DepOn (fun v ↦ ∏ b ∈ R, g b v) (coords blk R) :=
          DepOn.finset_prod R g fun b hb ↦
            (hg.hdep b).mono (fun i hi ↦ mem_coords.mpr
              ((Finset.mem_singleton.mp (mem_coords.mp hi)) ▸ hb))
        exact covExpect_congr_matrix hK hS (coords blk R) hdepR fun i hi j hj ↦
          hKS i j (fun hiX ↦ Finset.disjoint_left.mp hXR hiX (mem_coords.mp hi))
            (fun hjX ↦ Finset.disjoint_left.mp hXR hjX (mem_coords.mp hj))
      rw [hrest_eq] at hstep
      -- Rewrite `∑_{w ∈ (coords X)ᶜ}` as `∑_{b ∈ R} ∑_{w ∈ coords {b}}` via `coordDirDeriv_finset_prod_of_block`
      have hlink_sum :
          (∑ u ∈ coords blk X, ∑ w ∈ (coords blk X)ᶜ, K u w * ∫ t in (0 : ℝ)..1,
              covExpect (scaleCross (coords blk X) (clamp01 t) K)
                (fun v ↦ coordDirDeriv u F v * coordDirDeriv w (fun x ↦ ∏ b ∈ R, g b x) v)) =
          ∑ b ∈ R, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, K u w * ∫ t in (0 : ℝ)..1,
            covExpect (scaleCross (coords blk X) (clamp01 t) K)
              (fun v ↦ covPairFactor F g b u w v * ∏ c ∈ R.erase b, g c v) := by
        have hinner : ∀ u ∈ coords blk X,
            (∑ w ∈ (coords blk X)ᶜ, K u w * ∫ t in (0 : ℝ)..1,
                covExpect (scaleCross (coords blk X) (clamp01 t) K)
                  (fun v ↦ coordDirDeriv u F v * coordDirDeriv w (fun x ↦ ∏ b ∈ R, g b x) v)) =
            ∑ b ∈ R, ∑ w ∈ coords blk {b}, K u w * ∫ t in (0 : ℝ)..1,
              covExpect (scaleCross (coords blk X) (clamp01 t) K)
                (fun v ↦ covPairFactor F g b u w v * ∏ c ∈ R.erase b, g c v) := by
          intro u _
          rw [sum_compl_eq_sum_blocks blk hXR]
          · refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun w hw ↦ ?_
            have hwb : blk w = b := Finset.mem_singleton.mp (mem_coords.mp hw)
            congr 1
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            congr 1
            funext v
            rw [coordDirDeriv_finset_prod_of_block blk R hg.hdep (fun c ↦ (hg.hspg c).hcd) w v,
              hwb, if_pos hb]
            dsimp [covPairFactor]; ring
          · intro w _ hwR
            have h0 : (fun v ↦ coordDirDeriv u F v *
                coordDirDeriv w (fun x ↦ ∏ b ∈ R, g b x) v) = fun _ ↦ 0 := by
              funext v
              rw [coordDirDeriv_finset_prod_of_block blk R hg.hdep (fun c ↦ (hg.hspg c).hcd) w v,
                if_neg hwR, mul_zero]
            rw [h0]
            have hce0 : ∀ t : ℝ, covExpect (scaleCross (coords blk X) (clamp01 t) K)
                (fun _ ↦ (0 : ℝ)) = 0 := fun t ↦
              covExpect_const
                (covBand_scaleCross _ (clamp01_nonneg t) (clamp01_le_one t) hK) 0
            simp_rw [hce0]
            simp
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      rw [hlink_sum] at hstep
      -- Apply IH inside the `[0, 1]` integral for each `b ∈ R`
      have happly_ih : ∀ b ∈ R, ∀ u ∈ coords blk X, ∀ w ∈ coords blk {b}, ∀ t : ℝ,
          covExpect (scaleCross (coords blk X) (clamp01 t) K)
            (fun v ↦ covPairFactor F g b u w v * ∏ c ∈ R.erase b, g c v) =
          ∑ Y' ∈ (R.erase b).powerset,
            covAct blk g n (insert b X) (covPairFactor F g b u w)
              (scaleCross (coords blk X) (clamp01 t) K) Y' *
              covPartFn blk g S ((R.erase b) \ Y') := by
        intro b hb u _ w _ t
        have hbX : b ∉ X := Finset.disjoint_right.mp hXR hb
        have hdisj' : Disjoint (insert b X) (R.erase b) := by
          rw [Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase b R,
            Finset.disjoint_of_subset_right (Finset.erase_subset b R) hXR⟩
        have hcard' : (R.erase b).card ≤ n := by
          have := Finset.card_erase_lt_of_mem hb; omega
        refine ih (insert b X) (R.erase b) hdisj' hcard'
          (covPairFactor F g b u w)
          (depOn_covPairFactor blk u w hF_dep (hg.hdep b))
          (smoothPolyGrowth_covPairFactor hF_spg (hg.hspg b) u w)
          (covBand_scaleCross _ (clamp01_nonneg t) (clamp01_le_one t) hK)
          fun i j hi hj ↦ ?_
        have hiX : blk i ∉ X := fun h ↦ hi (Finset.mem_insert_of_mem h)
        have hjX : blk j ∉ X := fun h ↦ hj (Finset.mem_insert_of_mem h)
        have hi_c : i ∉ coords blk X := fun h ↦ hiX (mem_coords.mp h)
        have hj_c : j ∉ coords blk X := fun h ↦ hjX (mem_coords.mp h)
        rw [scaleCross_same _ _ _ ⟨fun h ↦ absurd h hi_c, fun h ↦ absurd h hj_c⟩]
        exact hKS i j hiX hjX
      have hpull_int :
          (∑ b ∈ R, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, K u w * ∫ t in (0 : ℝ)..1,
              covExpect (scaleCross (coords blk X) (clamp01 t) K)
                (fun v ↦ covPairFactor F g b u w v * ∏ c ∈ R.erase b, g c v)) =
          ∑ b ∈ R, ∑ Y' ∈ (R.erase b).powerset,
            (∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, K u w * ∫ t in (0 : ℝ)..1,
              covAct blk g n (insert b X) (covPairFactor F g b u w)
                (scaleCross (coords blk X) (clamp01 t) K) Y') *
              covPartFn blk g S ((R.erase b) \ Y') := by
        have h1 : ∀ b ∈ R,
            (∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, K u w * ∫ t in (0 : ℝ)..1,
                covExpect (scaleCross (coords blk X) (clamp01 t) K)
                  (fun v ↦ covPairFactor F g b u w v * ∏ c ∈ R.erase b, g c v)) =
            ∑ Y' ∈ (R.erase b).powerset,
              (∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, K u w * ∫ t in (0 : ℝ)..1,
                covAct blk g n (insert b X) (covPairFactor F g b u w)
                  (scaleCross (coords blk X) (clamp01 t) K) Y') *
                covPartFn blk g S ((R.erase b) \ Y') := by
          intro b hb
          have hcongr_u : ∀ u ∈ coords blk X, ∀ w ∈ coords blk {b},
              (∫ t in (0 : ℝ)..1,
                covExpect (scaleCross (coords blk X) (clamp01 t) K)
                  (fun v ↦ covPairFactor F g b u w v * ∏ c ∈ R.erase b, g c v)) =
              ∑ Y' ∈ (R.erase b).powerset,
                (∫ t in (0 : ℝ)..1,
                  covAct blk g n (insert b X) (covPairFactor F g b u w)
                    (scaleCross (coords blk X) (clamp01 t) K) Y') *
                  covPartFn blk g S ((R.erase b) \ Y') := by
            intro u hu w hw
            have heq_fn : (fun t : ℝ ↦ covExpect (scaleCross (coords blk X) (clamp01 t) K)
                (fun v ↦ covPairFactor F g b u w v * ∏ c ∈ R.erase b, g c v)) =
                fun t ↦ ∑ Y' ∈ (R.erase b).powerset,
                  covAct blk g n (insert b X) (covPairFactor F g b u w)
                    (scaleCross (coords blk X) (clamp01 t) K) Y' *
                  covPartFn blk g S ((R.erase b) \ Y') :=
              funext fun t ↦ happly_ih b hb u hu w hw t
            rw [heq_fn]
            have hcont_Y' : ∀ Y' : Finset V, Continuous fun t : ℝ ↦
                covAct blk g n (insert b X) (covPairFactor F g b u w)
                  (scaleCross (coords blk X) (clamp01 t) K) Y' := fun Y' ↦
              ((covAct_bound_and_continuous blk g hg c_lo c_hi n (insert b X)
                (covPairFactor F g b u w) Y'
                (smoothPolyGrowth_covPairFactor hF_spg (hg.hspg b) u w)).2
                (fun t ↦ scaleCross (coords blk X) (clamp01 t) K)
                (continuous_scaleCross_path _ continuous_const continuous_clamp01)
                (fun t ↦ covBand_scaleCross _ (clamp01_nonneg t) (clamp01_le_one t) hK))
            rw [intervalIntegral.integral_finsetSum fun Y' _ ↦
              ((hcont_Y' Y').mul continuous_const).intervalIntegrable 0 1]
            exact Finset.sum_congr rfl fun Y' _ ↦ intervalIntegral.integral_mul_const _ _
          have h2 : (∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, K u w * ∫ t in (0 : ℝ)..1,
                covExpect (scaleCross (coords blk X) (clamp01 t) K)
                  (fun v ↦ covPairFactor F g b u w v * ∏ c ∈ R.erase b, g c v)) =
              ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, K u w *
                ∑ Y' ∈ (R.erase b).powerset,
                  (∫ t in (0 : ℝ)..1,
                    covAct blk g n (insert b X) (covPairFactor F g b u w)
                      (scaleCross (coords blk X) (clamp01 t) K) Y') *
                    covPartFn blk g S ((R.erase b) \ Y') :=
            Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun w hw ↦ by
              rw [hcongr_u u hu w hw]
          rw [h2, triple_sum_reorder]
        exact Finset.sum_congr rfl h1
      rw [hpull_int] at hstep
      -- Reindex `∑_{b ∈ R} ∑_{Y' ⊆ R \ {b}}` to `∑_{Y ⊆ R, Y ≠ ∅} ∑_{b ∈ Y}` via `sum_erase_powerset_eq`
      rw [sum_erase_powerset_eq R (fun b Y' ↦
        (∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, K u w * ∫ t in (0 : ℝ)..1,
          covAct blk g n (insert b X) (covPairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) Y') *
        covPartFn blk g S ((R.erase b) \ Y'))] at hstep
      rw [hstep]
      have hpow_empty : (∅ : Finset V) ∈ R.powerset := Finset.empty_mem_powerset R
      rw [← Finset.add_sum_erase R.powerset
        (fun Y ↦ covAct blk g (n + 1) X F K Y * covPartFn blk g S (R \ Y)) hpow_empty]
      rw [covAct_succ_empty, Finset.sdiff_empty]
      congr 1
      rw [← Finset.add_sum_erase R.powerset _ hpow_empty]
      simp only [Finset.sum_empty, zero_add]
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      have hYne : Y ≠ ∅ := (Finset.mem_erase.mp hY).1
      rw [covAct_succ_of_ne hYne, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [erase_sdiff_erase_of_mem R hb]

end AllDepthCovariancePeeling

section PolymerExpansion

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [LinearOrder V]

/-- **Massive-covariance cluster activity `covPolymerAct`:**
    peels a non-empty cluster `X` starting from its least block `v₀ = X.min'`. -/
def covPolymerAct (blk : I → V) (g : V → (I → ℝ) → ℝ) (S : Matrix I I ℝ) (X : Finset V) : ℝ :=
  if hX : X.Nonempty then
    let v₀ := X.min' hX
    covAct blk g (X.card - 1) {v₀} (g v₀) S (X.erase v₀)
  else 0

theorem covPolymerAct_singleton (blk : I → V) (g : V → (I → ℝ) → ℝ) (S : Matrix I I ℝ)
    (b : V) :
    covPolymerAct blk g S {b} = covPartFn blk g S {b} := by
  unfold covPolymerAct covPartFn
  rw [dif_pos (Finset.singleton_nonempty b)]
  simp [Finset.min'_singleton, covAct_zero_empty]

/-- **Single-root cluster peeling recursion (`covPartFn_peel_at`):**
    Discharges the recursion hypothesis of `BKAR2b` for `covPartFn blk g S` at `v₀ = T.min' hT`:
    `covPartFn blk g S T = ∑_{X ⊆ T, v₀ ∈ X} covPolymerAct blk g S X * covPartFn blk g S (T \ X)`. -/
theorem covPartFn_peel_at {c_lo c_hi : ℝ} (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : SmoothBlockFactors blk g) {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S)
    {T : Finset V} (hT : T.Nonempty) :
    let v₀ := T.min' hT
    covPartFn blk g S T =
      ∑ X ∈ T.powerset.filter (fun X ↦ v₀ ∈ X),
        covPolymerAct blk g S X * covPartFn blk g S (T \ X) := by
  intro v₀
  have hv₀ : v₀ ∈ T := Finset.min'_mem T hT
  have hprod_split : covPartFn blk g S T =
      covExpect S (fun v ↦ g v₀ v * ∏ b ∈ T.erase v₀, g b v) := by
    unfold covPartFn
    congr 1; funext v
    exact (Finset.mul_prod_erase T (fun b ↦ g b v) hv₀).symm
  rw [hprod_split]
  have hdisj : Disjoint ({v₀} : Finset V) (T.erase v₀) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v₀ T)
  have hpeel := covPeeling_identity blk g hg hS (T.erase v₀).card {v₀} (T.erase v₀) hdisj
    le_rfl (g v₀) (hg.hdep v₀) (hg.hspg v₀) hS (fun _ _ _ _ ↦ rfl)
  rw [hpeel, sum_powerset_erase_eq T hv₀]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hv₀X : v₀ ∈ X := (Finset.mem_filter.mp hX).2
  have hXT : X ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  have hXne : X.Nonempty := ⟨v₀, hv₀X⟩
  have hmin : X.min' hXne = v₀ := by
    apply le_antisymm
    · exact Finset.min'_le X v₀ hv₀X
    · exact Finset.min'_le T (X.min' hXne) (hXT (Finset.min'_mem X hXne))
  have hsdiff : (T.erase v₀) \ (X.erase v₀) = T \ X := erase_sdiff_erase_of_mem T hv₀X
  rw [hsdiff]
  congr 1
  unfold covPolymerAct
  rw [dif_pos hXne]
  dsimp only
  rw [hmin]
  have hcard_er : (X.erase v₀).card = X.card - 1 := Finset.card_erase_of_mem hv₀X
  have hle_T : X.card - 1 ≤ (T.erase v₀).card := by
    rw [← hcard_er]
    exact Finset.card_le_card (Finset.erase_subset_erase v₀ hXT)
  exact covAct_eq_of_card_le blk g hcard_er hle_T le_rfl {v₀} (g v₀) S

/-- **ALL-DEPTH MASSIVE-COVARIANCE CLUSTER AND HARD-CORE POLYMER EXPANSION
    (`covPartFn_cluster_expansion`):**
    For any `S ∈ CovBand c_lo c_hi`, `SmoothBlockFactors blk g`, and finite block set `T` with
    `0 < covPartFn blk g S {b}` for every `b ∈ T`:
    1. `covPartFn blk g S T = ∑_{π ∈ bkarPartitions T} ∏_{X ∈ π} covPolymerAct blk g S X`;
    2. `covPartFn blk g S T / ∏_{b ∈ T} covPartFn blk g S {b} =
         ∑_{Γ ∈ bkarHardCoreConfigs T} ∏_{X ∈ Γ} (covPolymerAct blk g S X / ∏_{b ∈ X} covPartFn {b})`. -/
theorem covPartFn_cluster_expansion {c_lo c_hi : ℝ} (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : SmoothBlockFactors blk g) {S : Matrix I I ℝ} (hS : CovBand c_lo c_hi S)
    (T : Finset V) (h1 : ∀ b ∈ T, 0 < covPartFn blk g S {b}) :
    let K : Finset V → ℝ := fun X ↦
      covPolymerAct blk g S X / ∏ b ∈ X, covPartFn blk g S {b}
    covPartFn blk g S T =
      (∑ π ∈ bkarPartitions T, ∏ X ∈ π, covPolymerAct blk g S X) ∧
    covPartFn blk g S T / (∏ b ∈ T, covPartFn blk g S {b}) =
      ∑ Γ ∈ bkarHardCoreConfigs T, ∏ X ∈ Γ, K X :=
  bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum (covPartFn blk g S)
    (covPolymerAct blk g S) (covPartFn_empty blk g hS) (covPolymerAct_singleton blk g S)
    (fun R _ hR ↦ covPartFn_peel_at blk g hg hS hR) h1

/-- **Free-Gaussian multi-block cluster vanishing (`covPolymerAct_eq_zero_of_const`):**
    When every block factor `g b` is a constant `c b`, every multi-block massive-covariance
    cluster activity (`2 ≤ X.card`) vanishes identically (`covPolymerAct = 0`), unlike
    precision-matrix peeling where off-block determinant contributions persist at `g b ≡ 1`. -/
theorem covPolymerAct_eq_zero_of_const (blk : I → V) (c : V → ℝ) (S : Matrix I I ℝ)
    {X : Finset V} (hX2 : 2 ≤ X.card) :
    covPolymerAct blk (fun b _ ↦ c b) S X = 0 := by
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  unfold covPolymerAct
  rw [dif_pos hXne]
  dsimp only
  set v₀ := X.min' hXne
  have hv₀ : v₀ ∈ X := Finset.min'_mem X hXne
  have her_ne : X.erase v₀ ≠ ∅ := by
    intro h0
    have hc := Finset.card_erase_of_mem hv₀
    rw [h0, Finset.card_empty] at hc
    omega
  have hn_pos : ∃ m : ℕ, X.card - 1 = m + 1 := ⟨X.card - 2, by omega⟩
  obtain ⟨m, hm⟩ := hn_pos
  rw [hm, covAct_succ_of_ne her_ne]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun u _ ↦
    Finset.sum_eq_zero fun w _ ↦ ?_
  have hpf0 : covPairFactor (fun _ : I → ℝ ↦ c v₀) (fun a _ ↦ c a) b u w = fun _ ↦ 0 := by
    funext v
    unfold covPairFactor
    rw [coordDirDeriv_const, zero_mul]
  have hact0 : ∀ (n : ℕ) (A B : Finset V) (K : Matrix I I ℝ),
      covAct blk (fun a _ ↦ c a) n A (fun _ ↦ 0) K B = 0 := by
    intro n
    induction n with
    | zero =>
      intro A B K
      by_cases hB : B = ∅
      · subst hB
        simp [covAct_zero_empty, covExpect]
      · simp [covAct, hB]
    | succ k ih =>
      intro A B K
      by_cases hB : B = ∅
      · subst hB
        simp [covAct_succ_empty, covExpect]
      · rw [covAct_succ_of_ne hB]
        refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun p _ ↦
          Finset.sum_eq_zero fun q _ ↦ ?_
        have h0 : covPairFactor (fun _ : I → ℝ ↦ (0 : ℝ)) (fun a _ ↦ c a) d p q =
            fun _ ↦ 0 := by
          funext v; unfold covPairFactor; rw [coordDirDeriv_const, zero_mul]
        rw [h0]
        simp_rw [ih]
        simp
  rw [hpf0]
  simp_rw [hact0]
  simp

end PolymerExpansion

end

end Aperanton.MassiveCovarianceClusterPeelingAndCombesThomasDecay4D
