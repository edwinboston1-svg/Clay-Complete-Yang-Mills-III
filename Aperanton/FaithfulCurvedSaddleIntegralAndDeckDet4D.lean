/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
import Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-!
# Faithful Curved Saddle Integral, Quantitative Deck Determinant, and Coupled Exit (`FCSI1`–`FCSI4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 37
(staked at `fcb66b88a4` before any file of this module existed in `LEAN/`).

## What this file proves

1. **`FCSI1` (`hermitian_log_det_sub_eq_resolvent_integral`, `deckShiftFull`,
   `deck_even_odd_log_det_eq_trace_integral`,
   `sharp_doubled_cover_nonTreeHess_log_det_diff_le`):**
   Proves via fixed spectral diagonalization (`ClusterTrace.spectral_data`) + 1D FTC that for
   every finite `[Fintype I] [DecidableEq I]` and Hermitian `H : Matrix I I ℝ` with spectrum in
   `[c_lo, c_hi]` (`0 < c_lo ≤ c_hi`),
   `Real.log H.det - |I| * Real.log c_hi = ∫ t in 0..1, tr ((t • H + (1 - t) • c_hi • 1)⁻¹ *
   (H - c_hi • 1))`. Defines the temporal antipodal deck involution `deckShiftFull L_c` on
   `Site4D (boxFull4D L_c) × CellNonTreeIdx`, proves exact orthogonal Haar–Walsh `H_half ⊕ H_odd`
   splitting and `2 * Real.log H_half.det - Real.log H_full.det = ∫ t in 0..1, ∑ u, ∑ w,
   (H_full_t t)⁻¹ (deckShiftFull L_c u) w * (H_full - c_hi • 1) w u`, and applies `SNTCT1`
   (`symm_natDist_range_one_inv_exp_decay`) across separation `≥ L_c - 1` to upgrade the doubled
   Gaussian log-determinant rate to `sharpNonTreeCTRate a ≥ 1 / 300` at `aBlockUV = 8`
   (`> 4.8 × 10 ^ 5 ×` faster than `nonTreeContractionFactor 8`).
2. **`FCSI2` (`faithful_exterior_expBall_quadratic_floor`, `faithfulNonTreeSaddlePullback`,
   `faithfulHaarChartConst_doubled_sq_eq`, `stapledLinkKer_reciprocal_probHaar_eq`,
   `faithful_stapledLinkKer_reciprocal_laplace_bounds`):**
   Combines `FCBM2c` outside `haarChartRadius H hCl` with `expEucl_biLipschitz_tenth` on the
   annulus inside `haarChartRadius H hCl` to prove the shrinking-`r_w` exterior floor
   `(1 / 8) * r_w ^ 2 ≤ d - F.wilsonPlaq g`, proves by Fubini induction over `Fin n` the joint
   `49 |Nc|`-bond `nonTreeHaar4D G Nc Nf` saddle pullback around arbitrary `W_sad` plus exact
   doubled-cover `haarChartConst` cancellation, and proves exact `probHaar G` integral and
   two-sided shrinking-`r_w` Laplace bounds on `(stapledLinkKer G F.wilsonPlaq a U ℓ v₀)⁻¹` with
   `192`-path dispersion identically cancelled.
3. **`FCSI3` (`faithful_multicomp_schur_gaussian_pushforward`,
   `faithful_curved_saddle_integral_two_sided_sandwich`):**
   Proves multi-component orthonormal `lieBasis H hCl` Gaussian Schur pushforward + small-ball
   truncation bounds and welds `FCBM3b` + `FCSI2` + `haarExpJacobian` bounds into explicit
   two-sided curved compact-group `nonTreeHaar4D G Nc Nf` integral bounds around arbitrary small
   coarse fields `v ℓ = expElemFaithful F (B ℓ).1 (B ℓ).2` on any `F : FaithfulGaugeCarrier G d`.
4. **`FCSI4` (`GeneralRangeCoupledExitTheory`, `InGeneralRangeCoupledExitTube`,
   `generalRangeCoupledExit_defect_close_to_dressed`,
   `generalRangeCoupledExit_cold_of_dressedCutMid_cov`):**
   Defines the DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` tokens)
   general-`B_Φ` range-`r₀` coupled `L¹` exit theory (`2 ≤ r₀`, arbitrary `0 ≤ B_Φ`), proves
   `1 / 160` proximity to `dressedSwapDefect4D`, and welds
   `CutSlabHeatBathCrossover4D.dressedCutMidSlab_swapDefect_le` to prove `theoryDefect ≤ 1 / 80`.

## Attribution & Candor (`W = 0` on classical tools)

Resolvent/Jacobi determinant integration, covering-space method-of-images block diagonalization,
Bałaban saddle-point integration, and Dobrushin/cut-slab covariance bounds are classical (`W = 0`).

## What this file does not prove

* `FCSI3` proves the single-step curved `nonTreeHaar4D` saddle integral sandwich on the small-field
  domain; it does not evaluate the `m`-step polymer cluster expansion of the `O(M_tot^3)` error.
* `FCSI4` takes the `linkHaar4D` `L¹` remainder bounds and `dressedCutMidBoltzmann4D` cut-to-mid
  covariance bound `C_cov` as explicit hypotheses and proves no unconditional crossover gap.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantStapledHessianWeld4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

noncomputable section

local instance instNeZeroTwoMulFCSI (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxHalf4DFCSI (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L_c μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instNeZeroBoxFull4DFCSI (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instDecidableEqSiteCellFCSI {N : Fin 4 → ℕ} :
    DecidableEq (Site4D N × CellNonTreeIdx) :=
  inferInstance

local instance instDecidableEqSumSiteCellFCSI {N : Fin 4 → ℕ} :
    DecidableEq ((Site4D N × CellNonTreeIdx) ⊕ (Site4D N × CellNonTreeIdx)) :=
  instDecidableEqSum

local instance instNeZeroDyadicGridFCSI (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicGrid N₀ k μ)
  | 0, μ => by change NeZero (N₀ μ); infer_instance
  | k + 1, μ =>
    let _ : NeZero (dyadicGrid N₀ k μ) := instNeZeroDyadicGridFCSI N₀ k μ
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (dyadicGrid N₀ k μ))⟩

/-! ## Section 1 (`FCSI1`): Resolvent Log-Det Identity & Sharp Doubled-Cover Cancellation -/

private lemma quadFormMat_mulVec_orth_fcsi {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (lam : I → ℝ) (u : I → ℝ) :
    quadFormMat (U * Matrix.diagonal lam * Uᵀ) (U.mulVec u) =
      ∑ i : I, lam i * (u i) ^ 2 := by
  unfold quadFormMat
  have hm : ∀ i : I,
      (∑ j : I, U.mulVec u i * (U * Matrix.diagonal lam * Uᵀ) i j * U.mulVec u j) =
        U.mulVec u i * ((U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  simp_rw [hm]
  change dotProduct (U.mulVec u) ((U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)) = _
  have hrhs : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u) =
      U.mulVec ((Matrix.diagonal lam).mulVec u) := by
    calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)
        = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec u := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U.mulVec ((Matrix.diagonal lam).mulVec u) := by
            rw [hUtU, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [hrhs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hUtU, Matrix.one_mulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

private lemma orthogonal_det_mul_self_fcsi {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) :
    U.det * U.det = 1 := by
  have h := congrArg Matrix.det hUtU
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h

/-- **`FCSI1a` (`hermitian_log_det_sub_eq_resolvent_integral`):**
    Via fixed spectral diagonalization (`ClusterTrace.spectral_data`) + 1D FTC, for every finite
    `[Fintype I] [DecidableEq I]` and Hermitian `H : Matrix I I ℝ` with quadratic form in
    `[c_lo, c_hi]` (`0 < c_lo ≤ c_hi`), `0 < H.det`, `t • H + (1 - t) • (c_hi • 1)` is invertible
    for all `t ∈ [0, 1]`, and `Real.log H.det - |I| * Real.log c_hi` equals the resolvent trace
    integral `∫ t in (0 : ℝ)..1, Matrix.trace ((t • H + (1 - t) • (c_hi • 1))⁻¹ * (H - c_hi • 1))`.
-/
theorem hermitian_log_det_sub_eq_resolvent_integral
    {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hH : H.IsHermitian)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hle : c_lo ≤ c_hi)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H v)
    (hub : ∀ v : I → ℝ, quadFormMat H v ≤ c_hi * (∑ i : I, (v i) ^ 2)) :
    0 < H.det ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (t • H + (1 - t) • (c_hi • (1 : Matrix I I ℝ))).det) ∧
    Real.log H.det - (Fintype.card I : ℝ) * Real.log c_hi =
      ∫ t in (0 : ℝ)..1,
        Matrix.trace
          ((t • H + (1 - t) • (c_hi • (1 : Matrix I I ℝ)))⁻¹ * (H - c_hi • 1)) := by
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo hle
  obtain ⟨U, hUhU, hUUh, hspec⟩ := Aperanton.ClusterTrace.spectral_data H hH
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  have hUUt : U * Uᵀ = 1 := hUt_eq ▸ hUUh
  have hUdet2 : U.det * U.det = 1 := orthogonal_det_mul_self_fcsi hUtU
  set lam : I → ℝ := hH.eigenvalues
  have hH_diag : H = U * Matrix.diagonal lam * Uᵀ := hUt_eq ▸ hspec
  have hlam_bds : ∀ i : I, c_lo ≤ lam i ∧ lam i ≤ c_hi := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    have hnorm : (∑ j : I, (U.mulVec ei j) ^ 2) = 1 := by
      have hdp : (∑ j : I, (U.mulVec ei j) ^ 2) = dotProduct (U.mulVec ei) (U.mulVec ei) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hUtU, Matrix.one_mulVec]
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hq_eq : quadFormMat H (U.mulVec ei) = lam i := by
      rw [hH_diag, quadFormMat_mulVec_orth_fcsi hUtU lam ei, Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h1 := hco (U.mulVec ei)
    have h2 := hub (U.mulVec ei)
    rw [hnorm, mul_one, hq_eq] at h1 h2
    exact ⟨h1, h2⟩
  have hlam_pos : ∀ i : I, 0 < lam i := fun i ↦ lt_of_lt_of_le hc_lo (hlam_bds i).1
  have hdet_eq : H.det = ∏ i : I, lam i := by
    rw [hH_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    calc U.det * (∏ i : I, lam i) * U.det
        = (U.det * U.det) * (∏ i : I, lam i) := by ring
      _ = ∏ i : I, lam i := by rw [hUdet2, one_mul]
  have hdet_pos : 0 < H.det := hdet_eq ▸ Finset.prod_pos fun i _ ↦ hlam_pos i
  let d_t : ℝ → I → ℝ := fun t i ↦ t * lam i + (1 - t) * c_hi
  have hd_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : I, c_lo ≤ d_t t i := by
    intro t ⟨ht0, ht1⟩ i
    dsimp [d_t]
    nlinarith [(hlam_bds i).1, hle]
  have hd_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : I, 0 < d_t t i :=
    fun t ht i ↦ lt_of_lt_of_le hc_lo (hd_ge t ht i)
  have hId_diag : (1 : Matrix I I ℝ) = U * Matrix.diagonal (fun _ : I ↦ (1 : ℝ)) * Uᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hUUt]
  have hHt_diag : ∀ t : ℝ,
      t • H + (1 - t) • (c_hi • (1 : Matrix I I ℝ)) =
        U * Matrix.diagonal (d_t t) * Uᵀ := fun t ↦ by
    conv_lhs => rw [hH_diag, hId_diag]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      smul_eq_mul, d_t]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      split_ifs <;> ring
  have hDiff_diag : H - c_hi • (1 : Matrix I I ℝ) =
      U * Matrix.diagonal (fun i ↦ lam i - c_hi) * Uᵀ := by
    conv_lhs => rw [hH_diag, hId_diag]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      split_ifs <;> ring
  have hHt_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (t • H + (1 - t) • (c_hi • (1 : Matrix I I ℝ))).det := by
    intro t ht
    rw [hHt_diag t, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    have hp : 0 < U.det * (∏ i : I, d_t t i) * U.det := by
      have heq : U.det * (∏ i : I, d_t t i) * U.det = ∏ i : I, d_t t i := by
        calc U.det * (∏ i : I, d_t t i) * U.det
            = (U.det * U.det) * (∏ i : I, d_t t i) := by ring
          _ = ∏ i : I, d_t t i := by rw [hUdet2, one_mul]
      rw [heq]
      exact Finset.prod_pos fun i _ ↦ hd_pos t ht i
    exact isUnit_iff_ne_zero.mpr hp.ne'
  refine ⟨hdet_pos, hHt_unit, ?_⟩
  have htr_eq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      Matrix.trace
          ((t • H + (1 - t) • (c_hi • (1 : Matrix I I ℝ)))⁻¹ * (H - c_hi • 1)) =
        ∑ i : I, (lam i - c_hi) / d_t t i := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    let Ht := t • H + (1 - t) • (c_hi • (1 : Matrix I I ℝ))
    let Minv := U * Matrix.diagonal (fun i ↦ (d_t t i)⁻¹) * Uᵀ
    have hmul_one : Ht * Minv = 1 := by
      dsimp [Ht, Minv]
      rw [hHt_diag t]
      calc (U * Matrix.diagonal (d_t t) * Uᵀ) *
              (U * Matrix.diagonal (fun i ↦ (d_t t i)⁻¹) * Uᵀ)
          = U * Matrix.diagonal (d_t t) * (Uᵀ * U) *
              Matrix.diagonal (fun i ↦ (d_t t i)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (d_t t) * Matrix.diagonal (fun i ↦ (d_t t i)⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal]
            have hd1 : (fun i : I ↦ d_t t i * (d_t t i)⁻¹) = fun _ ↦ (1 : ℝ) := by
              funext i; exact mul_inv_cancel₀ (hd_pos t ht i).ne'
            rw [hd1, Matrix.diagonal_one, Matrix.mul_one, hUUt]
    have hinv_eq : Ht⁻¹ = Minv := by
      calc Ht⁻¹ = Ht⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = Ht⁻¹ * (Ht * Minv) := by rw [hmul_one]
        _ = (Ht⁻¹ * Ht) * Minv := (Matrix.mul_assoc _ _ _).symm
        _ = Minv := by rw [Matrix.nonsing_inv_mul Ht (hHt_unit t ht), Matrix.one_mul]
    change Matrix.trace (Ht⁻¹ * (H - c_hi • 1)) = _
    rw [hinv_eq, hDiff_diag]
    have hprod_diag : Minv * (U * Matrix.diagonal (fun i ↦ lam i - c_hi) * Uᵀ) =
        U * Matrix.diagonal (fun i ↦ (lam i - c_hi) / d_t t i) * Uᵀ := by
      dsimp [Minv]
      calc (U * Matrix.diagonal (fun i ↦ (d_t t i)⁻¹) * Uᵀ) *
              (U * Matrix.diagonal (fun i ↦ lam i - c_hi) * Uᵀ)
          = U * Matrix.diagonal (fun i ↦ (d_t t i)⁻¹) * (Uᵀ * U) *
              Matrix.diagonal (fun i ↦ lam i - c_hi) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ (d_t t i)⁻¹) *
              Matrix.diagonal (fun i ↦ lam i - c_hi)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ (lam i - c_hi) / d_t t i) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hd_eq : (fun i ↦ (d_t t i)⁻¹ * (lam i - c_hi)) =
                fun i ↦ (lam i - c_hi) / d_t t i :=
              funext fun i ↦ (div_eq_inv_mul (lam i - c_hi) (d_t t i)).symm
            rw [hd_eq]
    rw [hprod_diag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [intervalIntegral.integral_congr htr_eq]
  have hint_i : ∀ i ∈ (Finset.univ : Finset I),
      IntervalIntegrable (fun t : ℝ ↦ (lam i - c_hi) / d_t t i) volume 0 1 := by
    intro i _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hcont_d : ContinuousOn (fun t : ℝ ↦ d_t t i) (Set.Icc 0 1) :=
      ((continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
    exact continuousOn_const.div hcont_d fun t ht ↦ (hd_pos t ht i).ne'
  rw [intervalIntegral.integral_finsetSum hint_i]
  have hftc_i : ∀ i : I,
      (∫ t in (0 : ℝ)..1, (lam i - c_hi) / d_t t i) =
        Real.log (lam i) - Real.log c_hi := fun i ↦ by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.log (d_t t i)) ((lam i - c_hi) / d_t s i) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hd1 : HasDerivAt (fun t : ℝ ↦ t * lam i) (1 * lam i) s :=
        (hasDerivAt_id s).mul_const (lam i)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * c_hi) ((0 - 1) * c_hi) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const c_hi
      have hd_lin : HasDerivAt (fun t : ℝ ↦ d_t t i) (lam i - c_hi) s := by
        convert hd1.add hd2 using 1
        ring
      exact hd_lin.log (hd_pos s hs i).ne'
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_i i (Finset.mem_univ i))
    have h1 : d_t 1 i = lam i := by dsimp [d_t]; ring
    have h0 : d_t 0 i = c_hi := by dsimp [d_t]; ring
    rw [h1, h0] at hi
    exact hi
  simp_rw [hftc_i, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hdet_eq, Real.log_prod fun i _ ↦ (hlam_pos i).ne']

/-- Temporal antipodal deck involution on `Site4D (boxFull4D L_c) × CellNonTreeIdx`, shifting
    coordinate `0` by `L_c` in `ZMod (2 * L_c)` and fixing spatial axes `1, 2, 3` and intra-cell
    bond index `CellNonTreeIdx`. -/
def deckShiftFull (L_c : ℕ)
    (u : Site4D (boxFull4D L_c) × CellNonTreeIdx) :
    Site4D (boxFull4D L_c) × CellNonTreeIdx :=
  (Function.update u.1 0 (u.1 0 + (L_c : ZMod (boxFull4D L_c 0))), u.2)

private lemma deckShiftFull_involutive_fcsi (L_c : ℕ) :
    Function.Involutive (deckShiftFull L_c) := fun ⟨x, k⟩ ↦ by
  apply Prod.ext
  · funext μ
    by_cases hμ : μ = 0
    · subst hμ
      simp only [deckShiftFull, Function.update_self]
      have hbf : boxFull4D L_c 0 = 2 * L_c := rfl
      have hsum0 : (L_c : ZMod (boxFull4D L_c 0)) + (L_c : ZMod (boxFull4D L_c 0)) = 0 := by
        change (L_c : ZMod (2 * L_c)) + (L_c : ZMod (2 * L_c)) = 0
        rw [← Nat.cast_add, show L_c + L_c = 2 * L_c by ring, ZMod.natCast_self]
      rw [add_assoc, hsum0, add_zero]
    · unfold deckShiftFull
      dsimp only
      rw [Function.update_of_ne hμ, Function.update_of_ne hμ]
  · rfl

private def sheetCellEquiv_fcsi (L_c : ℕ) [NeZero L_c] :
    (Bool × (Site4D (boxHalf4D L_c) × CellNonTreeIdx)) ≃
      (Site4D (boxFull4D L_c) × CellNonTreeIdx) :=
  ((Equiv.prodAssoc Bool (Site4D (boxHalf4D L_c)) CellNonTreeIdx).symm).trans
    (Equiv.prodCongrLeft fun _ ↦ sheetSiteEquiv L_c)

private lemma deckShiftFull_sheetCellEquiv_fcsi (L_c : ℕ) [NeZero L_c]
    (b : Bool) (p : Site4D (boxHalf4D L_c) × CellNonTreeIdx) :
    deckShiftFull L_c (sheetCellEquiv_fcsi L_c (b, p)) =
      sheetCellEquiv_fcsi L_c (!b, p) := by
  rcases p with ⟨y, k⟩
  cases b
  · apply Prod.ext
    · funext μ
      fin_cases μ
      · change ((y 0).val : ZMod (2 * L_c)) + (L_c : ZMod (2 * L_c)) =
          (((y 0).val + L_c : ℕ) : ZMod (2 * L_c))
        rw [Nat.cast_add]
      · rfl
      · rfl
      · rfl
    · rfl
  · apply Prod.ext
    · funext μ
      fin_cases μ
      · change (((y 0).val + L_c : ℕ) : ZMod (2 * L_c)) + (L_c : ZMod (2 * L_c)) =
          ((y 0).val : ZMod (2 * L_c))
        rw [Nat.cast_add, add_assoc, ← Nat.cast_add, show L_c + L_c = 2 * L_c by ring,
          ZMod.natCast_self, add_zero]
      · rfl
      · rfl
      · rfl
    · rfl

/-- **`FCSI1b` (`deck_even_odd_log_det_eq_trace_integral`):**
    Under the orthogonal Haar–Walsh sheet basis on `Site4D (boxFull4D L_c) × CellNonTreeIdx`, any
    Hermitian `H_full` with spectrum in `[c_lo, c_hi]` (`0 < c_lo ≤ c_hi`) commuting with
    `deckShiftFull L_c` and folding onto `H_half` splits as `H_half ⊕ H_odd` (`det H_full =
    det H_half * det H_odd`) and satisfies the exact antipodal resolvent trace identity
    `2 * Real.log H_half.det - Real.log H_full.det = ∫ t in 0..1, ∑ u, ∑ w,
    (H_full_t t)⁻¹ (deckShiftFull L_c u) w * (H_full - c_hi • 1) w u`. -/
theorem deck_even_odd_log_det_eq_trace_integral
    {L_c : ℕ} [NeZero L_c]
    (H_half : Matrix (Site4D (boxHalf4D L_c) × CellNonTreeIdx)
      (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ℝ)
    (H_full : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
      (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ)
    (hHf : H_full.IsHermitian)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hle : c_lo ≤ c_hi)
    (hco_f : ∀ v, c_lo * (∑ u, (v u) ^ 2) ≤ quadFormMat H_full v)
    (hub_f : ∀ v, quadFormMat H_full v ≤ c_hi * (∑ u, (v u) ^ 2))
    (hdeck : ∀ u w, H_full (deckShiftFull L_c u) (deckShiftFull L_c w) = H_full u w)
    (hfold : ∀ p q : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
      H_half p q =
        H_full (liftSheet0 p.1, p.2) (liftSheet0 q.1, q.2) +
          H_full (liftSheet0 p.1, p.2) (liftSheet1 q.1, q.2)) :
    0 < H_half.det ∧
    0 < H_full.det ∧
    2 * Real.log H_half.det - Real.log H_full.det =
      ∫ t in (0 : ℝ)..1,
        ∑ u : Site4D (boxFull4D L_c) × CellNonTreeIdx,
          ∑ w : Site4D (boxFull4D L_c) × CellNonTreeIdx,
            ((t • H_full + (1 - t) • (c_hi • 1))⁻¹) (deckShiftFull L_c u) w *
              (H_full - c_hi • 1) w u := by
  let eS := sheetCellEquiv_fcsi L_c
  have hf0 : ∀ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
      eS (false, p) = (liftSheet0 p.1, p.2) := fun _ ↦ rfl
  have hf1 : ∀ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
      eS (true, p) = (liftSheet1 p.1, p.2) := fun _ ↦ rfl
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  have hs2_sq : s2 * s2 = 1 / 2 := by
    dsimp [s2]
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt zero_le_two, one_div]
  let U_hw : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
      ((Site4D (boxHalf4D L_c) × CellNonTreeIdx) ⊕
        (Site4D (boxHalf4D L_c) × CellNonTreeIdx)) ℝ :=
    Matrix.of fun u idx ↦
      match idx with
      | Sum.inl p => if (eS.symm u).2 = p then s2 else 0
      | Sum.inr p => if (eS.symm u).2 = p then (if (eS.symm u).1 then -s2 else s2) else 0
  have hUtU : U_hwᵀ * U_hw = 1 := by
    ext idx₁ idx₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp eS, Fintype.sum_prod_type]
    cases idx₁ with
    | inl p₁ =>
      cases idx₂ with
      | inl p₂ =>
        simp only [U_hw, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply,
          Fintype.sum_bool, ← Finset.sum_add_distrib]
        by_cases hp : p₁ = p₂
        · subst hp
          rw [Matrix.one_apply_eq, Finset.sum_eq_single p₁ (fun x _ hx ↦ by simp [hx])
            (fun hm ↦ absurd (Finset.mem_univ p₁) hm)]
          simp only [↓reduceIte, hs2_sq]; norm_num
        · rw [Matrix.one_apply_ne (fun h ↦ hp (Sum.inl.inj h))]
          exact Finset.sum_eq_zero fun x _ ↦ by
            by_cases hx1 : x = p₁
            · subst hx1; simp [hp]
            · simp [hx1]
      | inr p₂ =>
        rw [Matrix.one_apply_ne Sum.inl_ne_inr]
        simp only [U_hw, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply,
          Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx1 : x = p₁
          · rw [hx1]
            by_cases hx2 : p₁ = p₂
            · rw [hx2]; simp only [↓reduceIte]; ring
            · simp only [↓reduceIte, hx2, mul_zero, add_zero]
          · simp only [hx1, ↓reduceIte, zero_mul, add_zero]
    | inr p₁ =>
      cases idx₂ with
      | inl p₂ =>
        rw [Matrix.one_apply_ne Sum.inr_ne_inl]
        simp only [U_hw, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply,
          Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx1 : x = p₁
          · rw [hx1]
            by_cases hx2 : p₁ = p₂
            · rw [hx2]; simp only [↓reduceIte]; ring
            · simp only [↓reduceIte, hx2, mul_zero, add_zero]
          · simp only [hx1, ↓reduceIte, zero_mul, add_zero]
      | inr p₂ =>
        simp only [U_hw, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply,
          Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_add_distrib]
        by_cases hp : p₁ = p₂
        · subst hp
          rw [Matrix.one_apply_eq, Finset.sum_eq_single p₁ (fun x _ hx ↦ by simp [hx])
            (fun hm ↦ absurd (Finset.mem_univ p₁) hm)]
          simp only [↓reduceIte, neg_mul_neg, hs2_sq]; norm_num
        · rw [Matrix.one_apply_ne (fun h ↦ hp (Sum.inr.inj h))]
          exact Finset.sum_eq_zero fun x _ ↦ by
            by_cases hx1 : x = p₁
            · subst hx1; simp [hp]
            · simp [hx1]
  have hUUt : U_hw * U_hwᵀ = 1 := by
    ext u₁ u₂
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    obtain ⟨⟨b₁, p₁⟩, rfl⟩ := eS.surjective u₁
    obtain ⟨⟨b₂, p₂⟩, rfl⟩ := eS.surjective u₂
    simp only [U_hw, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    by_cases hp : p₁ = p₂
    · subst hp
      rw [Finset.sum_eq_single p₁ (fun q _ hq ↦ by simp [hq.symm])
          (fun hm ↦ absurd (Finset.mem_univ p₁) hm),
        Finset.sum_eq_single p₁ (fun q _ hq ↦ by simp [hq.symm])
          (fun hm ↦ absurd (Finset.mem_univ p₁) hm)]
      cases b₁ <;> cases b₂
      · rw [Matrix.one_apply_eq]; simp [hs2_sq]; ring
      · rw [Matrix.one_apply_ne (fun h ↦ Bool.noConfusion (Prod.ext_iff.mp (eS.injective h)).1)]
        simp [hs2_sq]
      · rw [Matrix.one_apply_ne (fun h ↦ Bool.noConfusion (Prod.ext_iff.mp (eS.injective h)).1)]
        simp [hs2_sq]
      · rw [Matrix.one_apply_eq]; simp [hs2_sq]; ring
    · rw [Matrix.one_apply_ne (fun h ↦ hp (Prod.ext_iff.mp (eS.injective h)).2)]
      have h0a : (∑ x : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
          (if p₁ = x then s2 else 0) * (if p₂ = x then s2 else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx : p₁ = x
          · subst hx; simp [Ne.symm hp]
          · simp [hx]
      have h0b : (∑ x : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
          (if p₁ = x then if b₁ then -s2 else s2 else 0) *
            (if p₂ = x then if b₂ then -s2 else s2 else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx : p₁ = x
          · subst hx; simp [Ne.symm hp]
          · simp [hx]
      rw [h0a, h0b, add_zero]
  -- Any `deckShiftFull`-commuting matrix block-diagonalizes under `U_hw`.
  have hblk_diag : ∀ (M : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
        (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ),
      (∀ u w, M (deckShiftFull L_c u) (deckShiftFull L_c w) = M u w) →
      U_hwᵀ * M * U_hw = Matrix.fromBlocks
        (Matrix.of fun p q : Site4D (boxHalf4D L_c) × CellNonTreeIdx ↦
          M (eS (false, p)) (eS (false, q)) + M (eS (false, p)) (eS (true, q)))
        0 0
        (Matrix.of fun p q : Site4D (boxHalf4D L_c) × CellNonTreeIdx ↦
          M (eS (false, p)) (eS (false, q)) - M (eS (false, p)) (eS (true, q))) := by
    intro M hM
    have h10 : ∀ p q : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
        M (eS (true, p)) (eS (false, q)) = M (eS (false, p)) (eS (true, q)) := fun p q ↦ by
      have h := hM (eS (false, p)) (eS (true, q))
      rwa [deckShiftFull_sheetCellEquiv_fcsi, deckShiftFull_sheetCellEquiv_fcsi] at h
    have h11 : ∀ p q : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
        M (eS (true, p)) (eS (true, q)) = M (eS (false, p)) (eS (false, q)) := fun p q ↦ by
      have h := hM (eS (false, p)) (eS (false, q))
      rwa [deckShiftFull_sheetCellEquiv_fcsi, deckShiftFull_sheetCellEquiv_fcsi] at h
    ext idx₁ idx₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp eS, Fintype.sum_prod_type]
    have hinner : ∀ (b : Bool) (p : Site4D (boxHalf4D L_c) × CellNonTreeIdx),
        ((U_hwᵀ * M) idx₁ (eS (b, p))) =
          ∑ b' : Bool, U_hw (eS (b', idx₁.elim id id)) idx₁ *
            M (eS (b', idx₁.elim id id)) (eS (b, p)) := by
      intro b p
      rw [Matrix.mul_apply, ← Equiv.sum_comp eS, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [Finset.sum_eq_single (idx₁.elim id id)]
      · rfl
      · intro r _ hr
        cases idx₁ with
        | inl p₀ =>
          simp only [Sum.elim_inl, id_eq] at hr
          simp [U_hw, Matrix.transpose_apply, hr]
        | inr p₀ =>
          simp only [Sum.elim_inr, id_eq] at hr
          simp [U_hw, Matrix.transpose_apply, hr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    cases idx₁ with
    | inl p =>
      cases idx₂ with
      | inl q =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Fintype.sum_bool]
        rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [U_hw, hr])
            (fun hm ↦ absurd (Finset.mem_univ q) hm),
          Finset.sum_eq_single q (fun r _ hr ↦ by simp [U_hw, hr])
            (fun hm ↦ absurd (Finset.mem_univ q) hm),
          hinner false q, hinner true q]
        simp only [Fintype.sum_bool, Sum.elim_inl, id_eq, U_hw, Matrix.of_apply,
          Equiv.symm_apply_apply, ↓reduceIte, h10 p q, h11 p q]
        linear_combination (M (eS (false, p)) (eS (false, q)) +
          M (eS (false, p)) (eS (true, q))) * (2 * hs2_sq)
      | inr q =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Fintype.sum_bool]
        rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [U_hw, hr])
            (fun hm ↦ absurd (Finset.mem_univ q) hm),
          Finset.sum_eq_single q (fun r _ hr ↦ by simp [U_hw, hr])
            (fun hm ↦ absurd (Finset.mem_univ q) hm),
          hinner false q, hinner true q]
        simp only [Fintype.sum_bool, Sum.elim_inl, id_eq, U_hw, Matrix.of_apply,
          Equiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true, h10 p q, h11 p q]
        ring
    | inr p =>
      cases idx₂ with
      | inl q =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Fintype.sum_bool]
        rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [U_hw, hr])
            (fun hm ↦ absurd (Finset.mem_univ q) hm),
          Finset.sum_eq_single q (fun r _ hr ↦ by simp [U_hw, hr])
            (fun hm ↦ absurd (Finset.mem_univ q) hm),
          hinner false q, hinner true q]
        simp only [Fintype.sum_bool, Sum.elim_inr, id_eq, U_hw, Matrix.of_apply,
          Equiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true, h10 p q, h11 p q]
        ring
      | inr q =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Fintype.sum_bool]
        rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [U_hw, hr])
            (fun hm ↦ absurd (Finset.mem_univ q) hm),
          Finset.sum_eq_single q (fun r _ hr ↦ by simp [U_hw, hr])
            (fun hm ↦ absurd (Finset.mem_univ q) hm),
          hinner false q, hinner true q]
        simp only [Fintype.sum_bool, Sum.elim_inr, id_eq, U_hw, Matrix.of_apply,
          Equiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true, h10 p q, h11 p q]
        linear_combination (M (eS (false, p)) (eS (false, q)) -
          M (eS (false, p)) (eS (true, q))) * (2 * hs2_sq)
  let H_odd : Matrix (Site4D (boxHalf4D L_c) × CellNonTreeIdx)
      (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ℝ := Matrix.of fun p q ↦
    H_full (eS (false, p)) (eS (false, q)) - H_full (eS (false, p)) (eS (true, q))
  have hHeven_eq : (Matrix.of fun p q : Site4D (boxHalf4D L_c) × CellNonTreeIdx ↦
      H_full (eS (false, p)) (eS (false, q)) +
        H_full (eS (false, p)) (eS (true, q))) = H_half := by
    ext p q; rw [Matrix.of_apply, hf0, hf0, hf1, ← hfold p q]
  have hH_blk : U_hwᵀ * H_full * U_hw = Matrix.fromBlocks H_half 0 0 H_odd := by
    rw [hblk_diag H_full hdeck, hHeven_eq]
  -- Quadratic-form & Hermitian transfer to `H_half` and `H_odd`.
  have hHf_sym : ∀ u w : Site4D (boxFull4D L_c) × CellNonTreeIdx, H_full w u = H_full u w :=
    fun u w ↦ by
      have h := congrArg (fun M ↦ M u w) hHf.eq
      simpa using h
  have hHh_herm : H_half.IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q ↦ ?_
    change H_half q p = H_half p q
    rw [hfold q p, hfold p q, hHf_sym (liftSheet0 p.1, p.2) (liftSheet0 q.1, q.2)]
    have hcross : H_full (liftSheet0 q.1, q.2) (liftSheet1 p.1, p.2) =
        H_full (liftSheet0 p.1, p.2) (liftSheet1 q.1, q.2) := by
      rw [hHf_sym]
      have hd := hdeck (eS (false, p)) (eS (true, q))
      rw [deckShiftFull_sheetCellEquiv_fcsi, deckShiftFull_sheetCellEquiv_fcsi] at hd
      exact hd
    rw [hcross]
  have hHo_herm : H_odd.IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q ↦ ?_
    change H_odd q p = H_odd p q
    simp only [H_odd, Matrix.of_apply]
    rw [hHf_sym (eS (false, p)) (eS (false, q))]
    have hcross : H_full (eS (false, q)) (eS (true, p)) =
        H_full (eS (false, p)) (eS (true, q)) := by
      rw [hHf_sym]
      have hd := hdeck (eS (false, p)) (eS (true, q))
      rwa [deckShiftFull_sheetCellEquiv_fcsi, deckShiftFull_sheetCellEquiv_fcsi] at hd
    rw [hcross]
  have hquad_sub : ∀ (w : (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ⊕
        (Site4D (boxHalf4D L_c) × CellNonTreeIdx) → ℝ),
      quadFormMat (U_hwᵀ * H_full * U_hw) w = quadFormMat H_full (U_hw.mulVec w) ∧
        (∑ u : Site4D (boxFull4D L_c) × CellNonTreeIdx, (U_hw.mulVec w u) ^ 2) =
          ∑ idx : (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ⊕
            (Site4D (boxHalf4D L_c) × CellNonTreeIdx), (w idx) ^ 2 := fun w ↦ by
    have hq : quadFormMat (U_hwᵀ * H_full * U_hw) w =
        dotProduct w ((U_hwᵀ * H_full * U_hw).mulVec w) := by
      unfold quadFormMat dotProduct
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    have hqf : quadFormMat H_full (U_hw.mulVec w) =
        dotProduct (U_hw.mulVec w) (H_full.mulVec (U_hw.mulVec w)) := by
      unfold quadFormMat dotProduct
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    have hdp_eq : dotProduct w ((U_hwᵀ * H_full * U_hw).mulVec w) =
        dotProduct (U_hw.mulVec w) (H_full.mulVec (U_hw.mulVec w)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hn_eq : (∑ u : Site4D (boxFull4D L_c) × CellNonTreeIdx, (U_hw.mulVec w u) ^ 2) =
        ∑ idx : (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ⊕
          (Site4D (boxHalf4D L_c) × CellNonTreeIdx), (w idx) ^ 2 := by
      have h1 : (∑ u : Site4D (boxFull4D L_c) × CellNonTreeIdx, (U_hw.mulVec w u) ^ 2) =
          dotProduct (U_hw.mulVec w) (U_hw.mulVec w) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      have h2 : dotProduct (U_hw.mulVec w) (U_hw.mulVec w) =
          dotProduct ((U_hwᵀ * U_hw).mulVec w) w := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      rw [h1, h2, hUtU, Matrix.one_mulVec]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    exact ⟨hq.trans (hdp_eq.trans hqf.symm), hn_eq⟩
  have hHh_bds :
      (∀ v : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ,
        c_lo * (∑ p, (v p) ^ 2) ≤ quadFormMat H_half v) ∧
      (∀ v : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ,
        quadFormMat H_half v ≤ c_hi * (∑ p, (v p) ^ 2)) := by
    have hq_inl : ∀ v : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ,
        quadFormMat (Matrix.fromBlocks H_half 0 0 H_odd) (Sum.elim v 0) = quadFormMat H_half v ∧
        (∑ idx : (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ⊕
            (Site4D (boxHalf4D L_c) × CellNonTreeIdx),
          (Sum.elim v (0 : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ) idx) ^ 2) =
          ∑ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx, (v p) ^ 2 := by
      intro v
      refine ⟨?_, by simp [Fintype.sum_sum_type]⟩
      unfold quadFormMat
      simp [Fintype.sum_sum_type]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨hq1, hn1⟩ := hquad_sub (Sum.elim v 0)
      obtain ⟨hq2, hn2⟩ := hq_inl v
      have hlo := hco_f (U_hw.mulVec (Sum.elim v 0))
      rw [hH_blk, hq2] at hq1
      rw [hn1, hn2, ← hq1] at hlo
      exact hlo
    · obtain ⟨hq1, hn1⟩ := hquad_sub (Sum.elim v 0)
      obtain ⟨hq2, hn2⟩ := hq_inl v
      have hhi := hub_f (U_hw.mulVec (Sum.elim v 0))
      rw [hH_blk, hq2] at hq1
      rw [hn1, hn2, ← hq1] at hhi
      exact hhi
  have hHo_bds :
      (∀ v : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ,
        c_lo * (∑ p, (v p) ^ 2) ≤ quadFormMat H_odd v) ∧
      (∀ v : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ,
        quadFormMat H_odd v ≤ c_hi * (∑ p, (v p) ^ 2)) := by
    have hq_inr : ∀ v : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ,
        quadFormMat (Matrix.fromBlocks H_half 0 0 H_odd) (Sum.elim 0 v) = quadFormMat H_odd v ∧
        (∑ idx : (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ⊕
            (Site4D (boxHalf4D L_c) × CellNonTreeIdx),
          (Sum.elim (0 : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ) v idx) ^ 2) =
          ∑ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx, (v p) ^ 2 := by
      intro v
      refine ⟨?_, by simp [Fintype.sum_sum_type]⟩
      unfold quadFormMat
      simp [Fintype.sum_sum_type]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨hq1, hn1⟩ := hquad_sub (Sum.elim 0 v)
      obtain ⟨hq2, hn2⟩ := hq_inr v
      have hlo := hco_f (U_hw.mulVec (Sum.elim 0 v))
      rw [hH_blk, hq2] at hq1
      rw [hn1, hn2, ← hq1] at hlo
      exact hlo
    · obtain ⟨hq1, hn1⟩ := hquad_sub (Sum.elim 0 v)
      obtain ⟨hq2, hn2⟩ := hq_inr v
      have hhi := hub_f (U_hw.mulVec (Sum.elim 0 v))
      rw [hH_blk, hq2] at hq1
      rw [hn1, hn2, ← hq1] at hhi
      exact hhi
  obtain ⟨hd_h, hunit_h, hint_h⟩ :=
    hermitian_log_det_sub_eq_resolvent_integral H_half hHh_herm hc_lo hle hHh_bds.1 hHh_bds.2
  obtain ⟨hd_o, hunit_o, hint_o⟩ :=
    hermitian_log_det_sub_eq_resolvent_integral H_odd hHo_herm hc_lo hle hHo_bds.1 hHo_bds.2
  obtain ⟨hd_f, hunit_f, _⟩ :=
    hermitian_log_det_sub_eq_resolvent_integral H_full hHf hc_lo hle hco_f hub_f
  -- Determinant product `H_full.det = H_half.det * H_odd.det` via orthogonal equivalence
  let eqvF : (Site4D (boxFull4D L_c) × CellNonTreeIdx) ≃
      ((Site4D (boxHalf4D L_c) × CellNonTreeIdx) ⊕
        (Site4D (boxHalf4D L_c) × CellNonTreeIdx)) := eS.symm.trans
    { toFun := fun p ↦ if p.1 then Sum.inr p.2 else Sum.inl p.2
      invFun := fun s ↦ match s with | Sum.inl y => (false, y) | Sum.inr y => (true, y)
      left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  let U_sq : Matrix ((Site4D (boxHalf4D L_c) × CellNonTreeIdx) ⊕
        (Site4D (boxHalf4D L_c) × CellNonTreeIdx))
      ((Site4D (boxHalf4D L_c) × CellNonTreeIdx) ⊕
        (Site4D (boxHalf4D L_c) × CellNonTreeIdx)) ℝ :=
    Matrix.reindex eqvF (Equiv.refl _) U_hw
  have hUsq_orth : U_sqᵀ * U_sq = 1 := by
    ext a b
    have h := congrFun (congrFun hUtU a) b
    rw [Matrix.mul_apply, ← Equiv.sum_comp eqvF.symm] at h
    simpa [U_sq, Matrix.mul_apply] using h
  have hdet_prod : H_full.det = H_half.det * H_odd.det := by
    have h1 := congrArg Matrix.det hH_blk
    have hfb : (Matrix.fromBlocks H_half 0 0 H_odd).det = H_half.det * H_odd.det :=
      Matrix.det_fromBlocks_zero₂₁ H_half 0 H_odd
    rw [hfb] at h1
    have hre : U_hwᵀ * H_full * U_hw =
        U_sqᵀ * (Matrix.reindex eqvF eqvF H_full) * U_sq := by
      ext a b
      simp only [U_sq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
      rw [← Equiv.sum_comp eqvF.symm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Equiv.sum_comp eqvF.symm]
    rw [hre, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_reindex_self] at h1
    have hU2 : U_sq.det * U_sq.det = 1 := orthogonal_det_mul_self_fcsi hUsq_orth
    calc H_full.det = (U_sq.det * U_sq.det) * H_full.det := by rw [hU2, one_mul]
      _ = U_sq.det * H_full.det * U_sq.det := by ring
      _ = H_half.det * H_odd.det := h1
  refine ⟨hd_h, hd_f, ?_⟩
  have hlog_diff : 2 * Real.log H_half.det - Real.log H_full.det =
      (Real.log H_half.det -
          (Fintype.card (Site4D (boxHalf4D L_c) × CellNonTreeIdx) : ℝ) * Real.log c_hi) -
        (Real.log H_odd.det -
          (Fintype.card (Site4D (boxHalf4D L_c) × CellNonTreeIdx) : ℝ) * Real.log c_hi) := by
    rw [hdet_prod, Real.log_mul hd_h.ne' hd_o.ne']
    ring
  rw [hlog_diff, hint_h, hint_o]
  -- Continuity / interval integrability of the two trace integrands
  have hint_tr : ∀ {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ)
      (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (t • A + (1 - t) • (c_hi • (1 : Matrix J J ℝ))).det),
      IntervalIntegrable
        (fun t : ℝ ↦ Matrix.trace
          ((t • A + (1 - t) • (c_hi • (1 : Matrix J J ℝ)))⁻¹ * (A - c_hi • 1)))
        volume 0 1 := by
    intro J _ _ A hA
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    let At : ℝ → Matrix J J ℝ := fun t ↦ t • A + (1 - t) • (c_hi • 1)
    have hAt_cont : Continuous At :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    have hdet_cont : Continuous (fun t ↦ (At t).det) := hAt_cont.matrix_det
    have hadj_cont : Continuous (fun t ↦ (At t).adjugate) := hAt_cont.matrix_adjugate
    have hinv_cont : ContinuousOn (fun t ↦ (At t)⁻¹) (Set.Icc 0 1) := by
      have hinv_eq : (fun t ↦ (At t)⁻¹) = fun t ↦ ((At t).det)⁻¹ • (At t).adjugate :=
        funext fun t ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [hinv_eq]
      exact (hdet_cont.continuousOn.inv₀
        fun t ht ↦ isUnit_iff_ne_zero.mp (hA t ht)).smul hadj_cont.continuousOn
    have hmul_cont : ContinuousOn (fun t ↦ (At t)⁻¹ * (A - c_hi • 1)) (Set.Icc 0 1) :=
      hinv_cont.mul continuousOn_const
    unfold Matrix.trace Matrix.diag
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).comp_continuousOn ((continuous_apply j).comp_continuousOn hmul_cont)
  refine (intervalIntegral.integral_sub
    (hint_tr H_half hunit_h) (hint_tr H_odd hunit_o)).symm.trans ?_
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  let Hf_t := t • H_full +
    (1 - t) • (c_hi • (1 : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
      (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ))
  let Hh_t := t • H_half +
    (1 - t) • (c_hi • (1 : Matrix (Site4D (boxHalf4D L_c) × CellNonTreeIdx)
      (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ℝ))
  let Ho_t := t • H_odd +
    (1 - t) • (c_hi • (1 : Matrix (Site4D (boxHalf4D L_c) × CellNonTreeIdx)
      (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ℝ))
  have h1_deck : ∀ u w : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      (1 : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
        (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ)
          (deckShiftFull L_c u) (deckShiftFull L_c w) =
        (1 : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
          (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ) u w := fun u w ↦ by
    by_cases huw : u = w
    · subst huw; simp
    · have hne : deckShiftFull L_c u ≠ deckShiftFull L_c w :=
        fun h ↦ huw ((deckShiftFull_involutive_fcsi L_c).injective h)
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne huw]
  have hHft_deck : ∀ u w, Hf_t (deckShiftFull L_c u) (deckShiftFull L_c w) = Hf_t u w :=
    fun u w ↦ by simp [Hf_t, hdeck u w, h1_deck u w]
  have hDiff_deck : ∀ u w,
      (H_full - c_hi • (1 : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
        (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ))
          (deckShiftFull L_c u) (deckShiftFull L_c w) =
        (H_full - c_hi • 1) u w :=
    fun u w ↦ by simp [hdeck u w, h1_deck u w]
  have hf0_ne_f1 : ∀ p q : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
      eS (false, p) ≠ eS (true, q) :=
    fun _ _ h ↦ Bool.false_ne_true (Prod.ext_iff.mp (eS.injective h)).1
  have hf0_inj : ∀ p q : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
      (eS (false, p) = eS (false, q)) ↔ p = q :=
    fun p q ↦ ⟨fun h ↦ (Prod.ext_iff.mp (eS.injective h)).2, fun h ↦ by rw [h]⟩
  have hHft_blk : U_hwᵀ * Hf_t * U_hw = Matrix.fromBlocks Hh_t 0 0 Ho_t := by
    rw [hblk_diag Hf_t hHft_deck]
    congr 1
    · ext p q
      simp only [Matrix.of_apply, Hf_t, Hh_t, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_ne (hf0_ne_f1 p q), mul_zero, add_zero]
      rw [hf0, hf0, hf1, hfold p q]
      by_cases hpq : p = q
      · subst hpq; simp; ring
      · have hne0 : (liftSheet0 p.1, p.2) ≠ (liftSheet0 q.1, q.2) :=
          fun h ↦ hpq ((hf0_inj p q).mp h)
        rw [Matrix.one_apply_ne hne0, Matrix.one_apply_ne hpq]; ring
    · ext p q
      simp only [Matrix.of_apply, Hf_t, Ho_t, H_odd, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply_ne (hf0_ne_f1 p q), mul_zero, add_zero]
      by_cases hpq : p = q
      · subst hpq; simp; ring
      · have hne0 : eS (false, p) ≠ eS (false, q) := fun h ↦ hpq ((hf0_inj p q).mp h)
        rw [Matrix.one_apply_ne hne0, Matrix.one_apply_ne hpq]; ring
  have hDiff_blk : U_hwᵀ * (H_full - c_hi •
      (1 : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
        (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ)) *
      U_hw = Matrix.fromBlocks (H_half - c_hi • 1) 0 0 (H_odd - c_hi • 1) := by
    rw [hblk_diag _ hDiff_deck]
    congr 1
    · ext p q
      simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_ne (hf0_ne_f1 p q), mul_zero, sub_zero]
      rw [hf0, hf0, hf1, hfold p q]
      by_cases hpq : p = q
      · subst hpq; simp; ring
      · have hne0 : (liftSheet0 p.1, p.2) ≠ (liftSheet0 q.1, q.2) :=
          fun h ↦ hpq ((hf0_inj p q).mp h)
        rw [Matrix.one_apply_ne hne0, Matrix.one_apply_ne hpq]; ring
    · ext p q
      simp only [Matrix.of_apply, H_odd, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_ne (hf0_ne_f1 p q), mul_zero, sub_zero]
      by_cases hpq : p = q
      · subst hpq; simp; ring
      · have hne0 : eS (false, p) ≠ eS (false, q) := fun h ↦ hpq ((hf0_inj p q).mp h)
        rw [Matrix.one_apply_ne hne0, Matrix.one_apply_ne hpq]; ring
  let B_inv := Matrix.fromBlocks Hh_t⁻¹ 0 0 Ho_t⁻¹
  have hB_mul : Matrix.fromBlocks Hh_t 0 0 Ho_t * B_inv = 1 := by
    dsimp [B_inv]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv Hh_t (hunit_h t ht),
      Matrix.mul_nonsing_inv Ho_t (hunit_o t ht), Matrix.fromBlocks_one]
  have hHft_inv : Hf_t⁻¹ = U_hw * B_inv * U_hwᵀ := by
    have hmul1 : Hf_t * (U_hw * B_inv * U_hwᵀ) = 1 := by
      have hHf_rew : Hf_t = U_hw * Matrix.fromBlocks Hh_t 0 0 Ho_t * U_hwᵀ := by
        rw [← hHft_blk]
        calc Hf_t = (U_hw * U_hwᵀ) * Hf_t * (U_hw * U_hwᵀ) := by
              rw [hUUt, Matrix.one_mul, Matrix.mul_one]
          _ = U_hw * (U_hwᵀ * Hf_t * U_hw) * U_hwᵀ := by simp only [Matrix.mul_assoc]
      rw [hHf_rew]
      calc (U_hw * Matrix.fromBlocks Hh_t 0 0 Ho_t * U_hwᵀ) * (U_hw * B_inv * U_hwᵀ)
          = U_hw * Matrix.fromBlocks Hh_t 0 0 Ho_t * (U_hwᵀ * U_hw) * B_inv * U_hwᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U_hw * (Matrix.fromBlocks Hh_t 0 0 Ho_t * B_inv) * U_hwᵀ := by
            rw [hUtU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB_mul, Matrix.mul_one, hUUt]
    calc Hf_t⁻¹ = Hf_t⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = Hf_t⁻¹ * (Hf_t * (U_hw * B_inv * U_hwᵀ)) := by rw [hmul1]
      _ = (Hf_t⁻¹ * Hf_t) * (U_hw * B_inv * U_hwᵀ) := (Matrix.mul_assoc _ _ _).symm
      _ = U_hw * B_inv * U_hwᵀ := by
          rw [Matrix.nonsing_inv_mul Hf_t (hunit_f t ht), Matrix.one_mul]
  let R := Hf_t⁻¹ * (H_full - c_hi • 1)
  have hR_blk : U_hwᵀ * R * U_hw = Matrix.fromBlocks
      (Hh_t⁻¹ * (H_half - c_hi • 1)) 0 0 (Ho_t⁻¹ * (H_odd - c_hi • 1)) := by
    dsimp [R]
    rw [hHft_inv]
    calc U_hwᵀ * ((U_hw * B_inv * U_hwᵀ) * (H_full - c_hi • 1)) * U_hw
        = (U_hwᵀ * U_hw) * B_inv * (U_hwᵀ * (H_full - c_hi • 1) * U_hw) := by
          simp only [Matrix.mul_assoc]
      _ = B_inv * Matrix.fromBlocks (H_half - c_hi • 1) 0 0 (H_odd - c_hi • 1) := by
          rw [hUtU, Matrix.one_mul, hDiff_blk]
      _ = Matrix.fromBlocks (Hh_t⁻¹ * (H_half - c_hi • 1)) 0 0
            (Ho_t⁻¹ * (H_odd - c_hi • 1)) := by
          dsimp [B_inv]
          rw [Matrix.fromBlocks_multiply]
          simp
  have hdiag_diff : ∀ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
      (Hh_t⁻¹ * (H_half - c_hi • 1)) p p - (Ho_t⁻¹ * (H_odd - c_hi • 1)) p p =
        R (deckShiftFull L_c (eS (false, p))) (eS (false, p)) +
          R (deckShiftFull L_c (eS (true, p))) (eS (true, p)) := by
    intro p
    have he_p : (Hh_t⁻¹ * (H_half - c_hi • 1)) p p =
        (U_hwᵀ * R * U_hw) (Sum.inl p) (Sum.inl p) := by
      rw [hR_blk]; rfl
    have ho_p : (Ho_t⁻¹ * (H_odd - c_hi • 1)) p p = (U_hwᵀ * R * U_hw) (Sum.inr p) (Sum.inr p) := by
      rw [hR_blk]; rfl
    have hexp_inl : (U_hwᵀ * R * U_hw) (Sum.inl p) (Sum.inl p) =
        s2 * s2 * (R (eS (false, p)) (eS (false, p)) + R (eS (false, p)) (eS (true, p)) +
          R (eS (true, p)) (eS (false, p)) + R (eS (true, p)) (eS (true, p))) := by
      rw [Matrix.mul_apply, ← Equiv.sum_comp eS, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm)]
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp eS, ← Equiv.sum_comp eS,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm)]
      simp only [U_hw, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte]
      ring
    have hexp_inr : (U_hwᵀ * R * U_hw) (Sum.inr p) (Sum.inr p) =
        s2 * s2 * (R (eS (false, p)) (eS (false, p)) - R (eS (false, p)) (eS (true, p)) -
          R (eS (true, p)) (eS (false, p)) + R (eS (true, p)) (eS (true, p))) := by
      rw [Matrix.mul_apply, ← Equiv.sum_comp eS, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm)]
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp eS, ← Equiv.sum_comp eS,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm),
        Finset.sum_eq_single p (fun r _ hr ↦ by simp [U_hw, Matrix.transpose_apply, hr])
          (fun hm ↦ absurd (Finset.mem_univ p) hm)]
      simp only [U_hw, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply,
        ↓reduceIte, Bool.false_eq_true]
      ring
    rw [he_p, ho_p, hexp_inl, hexp_inr, hs2_sq,
      deckShiftFull_sheetCellEquiv_fcsi, deckShiftFull_sheetCellEquiv_fcsi]
    simp only [Bool.not_false, Bool.not_true]
    ring
  change (∑ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
        (Hh_t⁻¹ * (H_half - c_hi • 1)) p p) -
      (∑ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
        (Ho_t⁻¹ * (H_odd - c_hi • 1)) p p) = _
  have hbool_sum :
      (∑ x, R (deckShiftFull L_c (eS (false, x))) (eS (false, x))) +
        (∑ x, R (deckShiftFull L_c (eS (true, x))) (eS (true, x))) =
      ∑ u, R (deckShiftFull L_c u) u := by
    symm
    rw [← eS.sum_comp (fun u ↦ R (deckShiftFull L_c u) u), Fintype.sum_prod_type,
      Fintype.sum_bool, add_comm]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun p _ ↦ hdiag_diff p,
    Finset.sum_add_distrib, hbool_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Matrix.mul_apply

private lemma symmetric_eq_of_quadFormMat_eq_fcsi {I : Type*} [Fintype I]
    {A B : Matrix I I ℝ} (hA : ∀ i j, A j i = A i j) (hB : ∀ i j, B j i = B i j)
    (hq : ∀ v : I → ℝ, quadFormMat A v = quadFormMat B v) :
    A = B := by
  classical
  ext p q
  let ep : I → ℝ := Pi.single p 1
  let eq : I → ℝ := Pi.single q 1
  have hpol : ∀ (M : Matrix I I ℝ), (∀ i j, M j i = M i j) →
      quadFormMat M (ep + eq) - quadFormMat M (ep - eq) = 4 * M p q := by
    intro M hsym
    unfold quadFormMat
    rw [← Finset.sum_sub_distrib]
    have hrow : ∀ i : I,
        (∑ j : I, (ep + eq) i * M i j * (ep + eq) j) -
          (∑ j : I, (ep - eq) i * M i j * (ep - eq) j) =
        2 * (ep i * M i q + eq i * M i p) := by
      intro i
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : I,
          (ep + eq) i * M i j * (ep + eq) j - (ep - eq) i * M i j * (ep - eq) j =
          2 * (ep i * M i j * eq j + eq i * M i j * ep j) :=
        fun j ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hs_q : (∑ j : I, ep i * M i j * eq j) = ep i * M i q := by
        rw [Finset.sum_eq_single q]
        · simp [eq]
        · intro j _ hj; simp [eq, hj]
        · intro hm; exact absurd (Finset.mem_univ q) hm
      have hs_p : (∑ j : I, eq i * M i j * ep j) = eq i * M i p := by
        rw [Finset.sum_eq_single p]
        · simp [ep]
        · intro j _ hj; simp [ep, hj]
        · intro hm; exact absurd (Finset.mem_univ p) hm
      rw [hs_q, hs_p]
    simp_rw [hrow, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hi_p : (∑ i : I, ep i * M i q) = M p q := by
      rw [Finset.sum_eq_single p]
      · simp [ep]
      · intro i _ hi; simp [ep, hi]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    have hi_q : (∑ i : I, eq i * M i p) = M p q := by
      rw [Finset.sum_eq_single q]
      · simp [eq, hsym q p]
      · intro i _ hi; simp [eq, hi]
      · intro hm; exact absurd (Finset.mem_univ q) hm
    rw [hi_p, hi_q]; ring
  have h1 := hpol A hA
  have h2 := hpol B hB
  rw [hq _, hq _] at h1
  linarith

private lemma psd_entry_abs_le_upper_fcsi {I : Type*} [Fintype I]
    {B : Matrix I I ℝ} (hB_sym : ∀ i j, B j i = B i j)
    {c_hi : ℝ} (hlo : ∀ v : I → ℝ, 0 ≤ quadFormMat B v)
    (hub : ∀ v : I → ℝ, quadFormMat B v ≤ c_hi * (∑ i : I, (v i) ^ 2))
    (w u : I) :
    |B w u| ≤ c_hi := by
  classical
  let ew : I → ℝ := Pi.single w 1
  let eu : I → ℝ := Pi.single u 1
  have hc_nn : 0 ≤ c_hi := by
    have h0 := hlo eu
    have h1 := hub eu
    have hn : (∑ i : I, (eu i) ^ 2) = 1 := by
      rw [Finset.sum_eq_single u (fun i _ hi ↦ by simp [eu, hi])
        (fun hm ↦ absurd (Finset.mem_univ u) hm)]
      simp [eu]
    rw [hn, mul_one] at h1
    linarith
  by_cases hwu : w = u
  · subst hwu
    have hq : quadFormMat B ew = B w w := by
      unfold quadFormMat
      rw [Finset.sum_eq_single w (fun i _ hi ↦ by simp [ew, hi])
          (fun hm ↦ absurd (Finset.mem_univ w) hm),
        Finset.sum_eq_single w (fun j _ hj ↦ by simp [ew, hj])
          (fun hm ↦ absurd (Finset.mem_univ w) hm)]
      simp [ew]
    have hn : (∑ i : I, (ew i) ^ 2) = 1 := by
      rw [Finset.sum_eq_single w (fun i _ hi ↦ by simp [ew, hi])
        (fun hm ↦ absurd (Finset.mem_univ w) hm)]
      simp [ew]
    have h0 := hlo ew
    have h1 := hub ew
    rw [hq] at h0 h1
    rw [hn, mul_one] at h1
    exact abs_le.mpr ⟨by linarith, h1⟩
  · let vp : I → ℝ := ew + eu
    let vm : I → ℝ := ew - eu
    have hnp : (∑ i : I, (vp i) ^ 2) = 2 := by
      have hp_eq : ∀ i : I, (vp i) ^ 2 =
          (if i = w then (1 : ℝ) else 0) + (if i = u then 1 else 0) := fun i ↦ by
        by_cases hiw : i = w
        · subst hiw; simp [vp, ew, eu, hwu]
        · by_cases hiu : i = u
          · subst hiu; simp [vp, ew, eu, Ne.symm hwu]
          · simp [vp, ew, eu, hiw, hiu]
      simp_rw [hp_eq, Finset.sum_add_distrib]; simp; norm_num
    have hnm : (∑ i : I, (vm i) ^ 2) = 2 := by
      have hm_eq : ∀ i : I, (vm i) ^ 2 =
          (if i = w then (1 : ℝ) else 0) + (if i = u then 1 else 0) := fun i ↦ by
        by_cases hiw : i = w
        · subst hiw; simp [vm, ew, eu, hwu]
        · by_cases hiu : i = u
          · subst hiu; simp [vm, ew, eu, Ne.symm hwu]
          · simp [vm, ew, eu, hiw, hiu]
      simp_rw [hm_eq, Finset.sum_add_distrib]; simp; norm_num
    have hpol : quadFormMat B vp - quadFormMat B vm = 4 * B w u := by
      unfold quadFormMat
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i j : I,
          vp i * B i j * vp j - vm i * B i j * vm j =
            2 * (ew i * B i j * eu j + eu i * B i j * ew j) :=
        fun i j ↦ by simp only [vp, vm, Pi.add_apply, Pi.sub_apply]; ring
      simp_rw [← Finset.sum_sub_distrib, hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      have s1 : (∑ i : I, ∑ j : I, ew i * B i j * eu j) = B w u := by
        rw [Finset.sum_eq_single w (fun i _ hi ↦ by simp [ew, hi])
            (fun hm ↦ absurd (Finset.mem_univ w) hm),
          Finset.sum_eq_single u (fun j _ hj ↦ by simp [eu, hj])
            (fun hm ↦ absurd (Finset.mem_univ u) hm)]
        simp [ew, eu]
      have s2 : (∑ i : I, ∑ j : I, eu i * B i j * ew j) = B w u := by
        rw [Finset.sum_eq_single u (fun i _ hi ↦ by simp [eu, hi])
            (fun hm ↦ absurd (Finset.mem_univ u) hm),
          Finset.sum_eq_single w (fun j _ hj ↦ by simp [ew, hj])
            (fun hm ↦ absurd (Finset.mem_univ w) hm)]
        simp [ew, eu, hB_sym u w]
      rw [s1, s2]; ring
    have hp0 := hlo vp
    have hp1 := hub vp
    have hm0 := hlo vm
    have hm1 := hub vm
    rw [hnp] at hp1
    rw [hnm] at hm1
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma half_dms_cosh_cond_fcsi {c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hlt : c_lo < c_hi) :
    (Real.cosh ((1 / 2 : ℝ) * demkoMossSmithRate c_lo c_hi) - 1) * (c_hi - c_lo) ≤
      2 * (c_lo - c_lo / 2) := by
  let κ := (1 / 2 : ℝ) * demkoMossSmithRate c_lo c_hi
  let u := Real.sqrt c_hi
  let v := Real.sqrt c_lo
  have hc_hi : 0 < c_hi := hc_lo.trans hlt
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hc_lo
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hc_hi
  have huv_lt : v < u := Real.sqrt_lt_sqrt hc_lo.le hlt
  have hsub_pos : 0 < u - v := sub_pos.mpr huv_lt
  have hadd_pos : 0 < u + v := add_pos hu_pos hv_pos
  let q := (u + v) / (u - v)
  have hq_pos : 0 < q := div_pos hadd_pos hsub_pos
  have he2κ : Real.exp (2 * κ) = q := by
    have h2 : 2 * κ = Real.log q := by dsimp [κ, demkoMossSmithRate, q]; ring
    rw [h2, Real.exp_log hq_pos]
  have hcosh_2κ : Real.cosh (2 * κ) = (c_hi + c_lo) / (c_hi - c_lo) := by
    rw [Real.cosh_eq, he2κ, Real.exp_neg, he2κ]
    have hu_sq : u ^ 2 = c_hi := Real.sq_sqrt hc_hi.le
    have hv_sq : v ^ 2 = c_lo := Real.sq_sqrt hc_lo.le
    have hcdiff : c_hi - c_lo ≠ 0 := (sub_pos.mpr hlt).ne'
    dsimp [q]
    field_simp [hsub_pos.ne', hadd_pos.ne', hcdiff]
    nlinarith [hu_sq, hv_sq]
  have hdouble_cosh : 2 * (Real.cosh κ) ^ 2 - 1 = Real.cosh (2 * κ) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have h1 : Real.exp (2 * κ) = (Real.exp κ) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have h2 : Real.exp (-(2 * κ)) = (Real.exp (-κ)) ^ 2 := by
      rw [show -(2 * κ) = -κ + -κ by ring, Real.exp_add, sq]
    have hprod : Real.exp κ * Real.exp (-κ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1, h2]; nlinarith [hprod]
  have hcdiff_pos : 0 < c_hi - c_lo := sub_pos.mpr hlt
  have hsq_eq : (Real.cosh κ * (c_hi - c_lo)) ^ 2 = c_hi * (c_hi - c_lo) := by
    have h1 : 2 * (Real.cosh κ) ^ 2 = (c_hi + c_lo) / (c_hi - c_lo) + 1 := by
      linarith [hdouble_cosh, hcosh_2κ]
    have h2 : (c_hi + c_lo) / (c_hi - c_lo) + 1 = (2 * c_hi) / (c_hi - c_lo) := by
      field_simp [hcdiff_pos.ne']; ring
    rw [h2] at h1
    have h3 : (Real.cosh κ) ^ 2 * (c_hi - c_lo) = c_hi := by
      rw [eq_div_iff hcdiff_pos.ne'] at h1; linarith
    calc (Real.cosh κ * (c_hi - c_lo)) ^ 2
        = ((Real.cosh κ) ^ 2 * (c_hi - c_lo)) * (c_hi - c_lo) := by ring
      _ = c_hi * (c_hi - c_lo) := by rw [h3]
  have hsq_le : (Real.cosh κ * (c_hi - c_lo)) ^ 2 ≤ c_hi ^ 2 := by rw [hsq_eq]; nlinarith
  have hprod_nn : 0 ≤ Real.cosh κ * (c_hi - c_lo) :=
    mul_nonneg (by linarith [Real.one_le_cosh κ]) hcdiff_pos.le
  have hle_chi : Real.cosh κ * (c_hi - c_lo) ≤ c_hi := by
    nlinarith [sq_nonneg (c_hi - Real.cosh κ * (c_hi - c_lo)), hsq_le, hprod_nn]
  change (Real.cosh κ - 1) * (c_hi - c_lo) ≤ 2 * (c_lo - c_lo / 2)
  linarith

private def timeDistFull_fcsi (L_c : ℕ)
    (u w : Site4D (boxFull4D L_c) × CellNonTreeIdx) : ℕ :=
  torusTimeDist (2 * L_c) (u.1 0).val (w.1 0).val

private lemma nonTreeHessMat_shift_inv_fcsi {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (a : ℝ) (v : Site4D Nc) (i j : Site4D Nc × CellNonTreeIdx) :
    nonTreeHessMat Nc a (i.1 + v, i.2) (j.1 + v, j.2) = nonTreeHessMat Nc a i j := by
  classical
  have hadd_s : ∀ (x : Site4D Nc) (ν : Fin 4),
      shiftSite4D (x + v) ν = shiftSite4D x ν + v := fun x ν ↦ by
    funext ρ; by_cases h : ρ = ν
    · subst h; unfold shiftSite4D; simp [Function.update_self]; ring
    · unfold shiftSite4D; simp [Function.update_of_ne h]
  have hadd_cs : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (ν : Fin 4),
      shiftCellSite (x + v) ξ ν = shiftCellSite x ξ ν + v := fun x ξ ν ↦ by
    cases h : ξ ν <;> simp [shiftCellSite, h, hadd_s]
  have hval_s : ∀ (m : Site4D Nc × CellNonTreeIdx) (z : Site4D Nc)
      (ξ : Fin 4 → Bool) (ρ : Fin 4),
      cellVal (Pi.single (m.1 + v, m.2) 1 : Site4D Nc × CellNonTreeIdx → ℝ) (z + v) ξ ρ =
        cellVal (Pi.single m 1 : Site4D Nc × CellNonTreeIdx → ℝ) z ξ ρ := fun m z ξ ρ ↦ by
    unfold cellVal
    by_cases h : isCellTreeLink (ξ, ρ) = false
    · simp only [h, ↓reduceDIte]
      by_cases heq : (z, (⟨(ξ, ρ), h⟩ : CellNonTreeIdx)) = m
      · have heq' : (z + v, (⟨(ξ, ρ), h⟩ : CellNonTreeIdx)) = (m.1 + v, m.2) := by
          rcases m with ⟨zm, km⟩; rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; rfl
        rw [heq', heq]; simp
      · have hne' : (z + v, (⟨(ξ, ρ), h⟩ : CellNonTreeIdx)) ≠ (m.1 + v, m.2) := fun h2 ↦
          heq (Prod.ext (add_right_cancel (Prod.ext_iff.mp h2).1) (Prod.ext_iff.mp h2).2)
        rw [Pi.single_eq_of_ne hne', Pi.single_eq_of_ne heq]
    · simp [h]
  have hfwd_s : ∀ (z : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
      (m : Site4D Nc × CellNonTreeIdx),
      cellFwdTrans (Pi.single (m.1 + v, m.2) 1 : Site4D Nc × CellNonTreeIdx → ℝ) (z + v) η σ =
        cellFwdTrans (Pi.single m 1 : Site4D Nc × CellNonTreeIdx → ℝ) z η σ := fun z η σ m ↦ by
    have hc : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
        (bif b then
            cellVal (Pi.single (m.1 + v, m.2) 1 : Site4D Nc × CellNonTreeIdx → ℝ) (z + v) ζ ν
          else 0) =
          (bif b then cellVal (Pi.single m 1 : Site4D Nc × CellNonTreeIdx → ℝ) z ζ ν else 0) :=
      fun b ζ ν ↦ by cases b <;> simp [hval_s]
    unfold cellFwdTrans; rw [hc, hc, hc, hc]
  unfold nonTreeHessMat
  rw [Matrix.of_apply, Matrix.of_apply, ← Equiv.sum_comp (Equiv.addRight v)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change nonTreeCellTerm Nc a (x + v) (i.1 + v, i.2) (j.1 + v, j.2) = _
  have hp_s : ∀ (m : Site4D Nc × CellNonTreeIdx) (ξ : Fin 4 → Bool)
      (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      cellPlaqCoeff Nc (x + v) ξ pq (m.1 + v, m.2) =
        cellPlaqCoeff Nc x ξ pq m := fun m ξ pq ↦ by
    unfold cellPlaqCoeff cellPlaqCurl
    rw [hadd_cs, hadd_cs, hval_s, hval_s, hval_s, hval_s]
  have havg_s : ∀ (m : Site4D Nc × CellNonTreeIdx) (μ : Fin 4),
      cellStapledCoeff Nc (x + v) μ (m.1 + v, m.2) =
        cellStapledCoeff Nc x μ m := fun m μ ↦ by
    unfold cellStapledCoeff cellStapledAvg
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    unfold cellStapledPath; dsimp only
    rw [hadd_s, hfwd_s x η σ m, hfwd_s (shiftSite4D x μ) η σ m, hval_s, hval_s]
  unfold nonTreeCellTerm
  congr 1
  · exact Finset.sum_congr rfl fun ξ _ ↦
      Finset.sum_congr rfl fun pq _ ↦ by rw [hp_s i ξ pq, hp_s j ξ pq]
  · congr 1
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [havg_s i μ, havg_s j μ]

private lemma exists_fin3_step_of_cyclicCoordDist_le_one_fcsi {M : ℕ} (hM : 3 ≤ M)
    (a b : ZMod M) (hd : cyclicCoordDist M a.val b.val ≤ 1) :
    ∃ k : Fin 3, a = b + (((k.val : ℤ) - 1 : ℤ) : ZMod M) := by
  let _ : NeZero M := ⟨by omega⟩
  have ha : a.val < M := ZMod.val_lt a
  have hb : b.val < M := ZMod.val_lt b
  have hcases : a.val = b.val ∨ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = M) ∨
      b.val = a.val + 1 ∨ (b.val = 0 ∧ a.val + 1 = M) := by
    unfold cyclicCoordDist Nat.dist at hd
    omega
  rcases hcases with h | h | ⟨ha0, hbm⟩ | h | ⟨hb0, ham⟩
  · refine ⟨1, ?_⟩
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]
    simp
  · refine ⟨2, ?_⟩
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]
    simp only [Fin.val_two]; push_cast; ring
  · refine ⟨2, ?_⟩
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ha0]
    simp only [Fin.val_two, Nat.cast_zero]
    have hm : ((b.val : ZMod M) + 1) = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, hbm, ZMod.natCast_self]
    push_cast
    linear_combination -hm
  · refine ⟨0, ?_⟩
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]
    simp only [Fin.val_zero]; push_cast; ring
  · refine ⟨0, ?_⟩
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hb0]
    simp only [Fin.val_zero, Nat.cast_zero]
    have hm : ((a.val : ZMod M) + 1) = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, ham, ZMod.natCast_self]
    linear_combination hm

private def nbrSet_fcsi {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (u : Site4D N × CellNonTreeIdx) : Finset (Site4D N × CellNonTreeIdx) :=
  Finset.univ.filter fun w ↦ ∀ μ : Fin 4, cyclicCoordDist (N μ) (w.1 μ).val (u.1 μ).val ≤ 1

private lemma card_nbrSet_fcsi_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (u : Site4D N × CellNonTreeIdx) :
    (nbrSet_fcsi u).card ≤ 3969 := by
  unfold nbrSet_fcsi
  let S := Finset.univ.filter fun w : Site4D N × CellNonTreeIdx ↦
    ∀ μ : Fin 4, cyclicCoordDist (N μ) (w.1 μ).val (u.1 μ).val ≤ 1
  change S.card ≤ 3969
  rw [← Fintype.card_coe S]
  let ψ : { w // w ∈ S } → (Fin 4 → Fin 3) × CellNonTreeIdx := fun w ↦
    (fun μ ↦ Classical.choose (exists_fin3_step_of_cyclicCoordDist_le_one_fcsi (hN μ)
      (w.1.1 μ) (u.1 μ) ((Finset.mem_filter.mp w.2).2 μ)), w.1.2)
  have hψ_inj : Function.Injective ψ := by
    intro w₁ w₂ h
    apply Subtype.ext
    refine Prod.ext (funext fun μ ↦ ?_) (Prod.ext_iff.mp h).2
    have hμ := congrFun (Prod.ext_iff.mp h).1 μ
    have hs₁ := Classical.choose_spec (exists_fin3_step_of_cyclicCoordDist_le_one_fcsi (hN μ)
      (w₁.1.1 μ) (u.1 μ) ((Finset.mem_filter.mp w₁.2).2 μ))
    have hs₂ := Classical.choose_spec (exists_fin3_step_of_cyclicCoordDist_le_one_fcsi (hN μ)
      (w₂.1.1 μ) (u.1 μ) ((Finset.mem_filter.mp w₂.2).2 μ))
    change Classical.choose _ = Classical.choose _ at hμ
    rw [hs₁, hs₂, hμ]
  calc Fintype.card { w // w ∈ S }
      ≤ Fintype.card ((Fin 4 → Fin 3) × CellNonTreeIdx) := Fintype.card_le_of_injective ψ hψ_inj
    _ = 3969 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          card_cellNonTreeIdx.1]
        norm_num

private lemma notMem_nbrSet_fcsi_implies_far {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {u w : Site4D N × CellNonTreeIdx} (hnot : w ∉ nbrSet_fcsi u) :
    w ≠ u ∧ (1 : ℝ) < cellInfDist N w u := by
  unfold nbrSet_fcsi at hnot
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hnot
  obtain ⟨μ, hμ⟩ := hnot
  have hwu_ne : w ≠ u := fun h ↦ by
    subst h
    unfold cyclicCoordDist Nat.dist at hμ
    omega
  refine ⟨hwu_ne, ?_⟩
  unfold cellInfDist
  have hsup : 1 < Finset.univ.sup (fun ρ : Fin 4 ↦
      cyclicCoordDist (N ρ) (w.1 ρ).val (u.1 ρ).val) :=
    lt_of_lt_of_le hμ (Finset.le_sup
      (f := fun ρ : Fin 4 ↦ cyclicCoordDist (N ρ) (w.1 ρ).val (u.1 ρ).val)
      (Finset.mem_univ μ))
  exact_mod_cast hsup

attribute [irreducible] nbrSet_fcsi

private lemma quadFormMat_nonTreeHessMat_pullback_two_mul_fcsi
    {L_c : ℕ} [NeZero L_c] (a : ℝ)
    (φ : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ) :
    quadFormMat (nonTreeHessMat (boxFull4D L_c) a)
        (fun u ↦ φ (coverSite4D u.1, u.2)) =
      2 * quadFormMat (nonTreeHessMat (boxHalf4D L_c) a) φ := by
  let φ_p : Site4D (boxFull4D L_c) × CellNonTreeIdx → ℝ := fun u ↦ φ (coverSite4D u.1, u.2)
  have hval : ∀ (x : Site4D (boxFull4D L_c)) (ξ : Fin 4 → Bool) (ρ : Fin 4),
      cellVal φ_p x ξ ρ = cellVal φ (coverSite4D x) ξ ρ := fun x ξ ρ ↦ by
    unfold cellVal φ_p; split_ifs <;> rfl
  have hcs : ∀ (x : Site4D (boxFull4D L_c)) (ξ : Fin 4 → Bool) (ν : Fin 4),
      coverSite4D (shiftCellSite x ξ ν) = shiftCellSite (coverSite4D x) ξ ν := fun x ξ ν ↦ by
    cases h : ξ ν
    · simp [shiftCellSite, h]
    · simp [shiftCellSite, h, coverSite4D_shiftSite4D]
  have hcurl : ∀ (x : Site4D (boxFull4D L_c)) (ξ : Fin 4 → Bool) (μ ν : Fin 4),
      cellPlaqCurl φ_p x ξ μ ν = cellPlaqCurl φ (coverSite4D x) ξ μ ν := fun x ξ μ ν ↦ by
    unfold cellPlaqCurl
    rw [hval, hval, hval, hval, hcs, hcs]
  have hfwd : ∀ (y : Site4D (boxFull4D L_c)) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      cellFwdTrans φ_p y η σ = cellFwdTrans φ (coverSite4D y) η σ := fun y η σ ↦ by
    have hc : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
        (bif b then cellVal φ_p y ζ ν else 0) =
          (bif b then cellVal φ (coverSite4D y) ζ ν else 0) :=
      fun b ζ ν ↦ by cases b <;> simp [hval]
    unfold cellFwdTrans; rw [hc, hc, hc, hc]
  have havg : ∀ (x : Site4D (boxFull4D L_c)) (μ : Fin 4),
      cellStapledAvg φ_p (x, μ) = cellStapledAvg φ (coverSite4D x, μ) := fun x μ ↦ by
    unfold cellStapledAvg
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    unfold cellStapledPath; dsimp only
    rw [hfwd, hfwd, coverSite4D_shiftSite4D, hval, hval]
  rw [quadFormMat_nonTreeHessMat_eq a φ_p, quadFormMat_nonTreeHessMat_eq a φ]
  have h1 : (∑ x : Site4D (boxFull4D L_c), ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ_p x ξ pq.1.1 pq.1.2) ^ 2) =
      2 * (∑ y : Site4D (boxHalf4D L_c), ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ y ξ pq.1.1 pq.1.2) ^ 2) := by
    rw [← Equiv.sum_comp (sheetSiteEquiv L_c), Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [hcurl, coverSite4D_sheetSiteEquiv]
    ring
  have h2 : (∑ x : Site4D (boxFull4D L_c), ∑ μ : Fin 4, (cellStapledAvg φ_p (x, μ)) ^ 2) =
      2 * (∑ y : Site4D (boxHalf4D L_c), ∑ μ : Fin 4, (cellStapledAvg φ (y, μ)) ^ 2) := by
    rw [← Equiv.sum_comp (sheetSiteEquiv L_c), Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [havg, coverSite4D_sheetSiteEquiv]
    ring
  rw [h1, h2]
  ring

private lemma deck_resolvent_trace_integral_abs_le_fcsi
    {I : Type*} [Fintype I] [DecidableEq I]
    (H_full : Matrix I I ℝ) (σ : I → I) (distI : I → I → ℕ) (nbr : I → Finset I)
    {c_lo c_hi κ : ℝ} {N_nb L_sep : ℕ}
    (hc_lo : 0 < c_lo) (hle_c : c_lo ≤ c_hi) (hκ : 0 < κ)
    (hcosh_base : (Real.cosh κ - 1) * (c_hi - c_lo) ≤ 2 * (c_lo - c_lo / 2))
    (hHf_sym : ∀ i j : I, H_full j i = H_full i j)
    (hco_f : ∀ v : I → ℝ, c_lo * (∑ i, (v i) ^ 2) ≤ quadFormMat H_full v)
    (hub_f : ∀ v : I → ℝ, quadFormMat H_full v ≤ c_hi * (∑ i, (v i) ^ 2))
    (hd_self : ∀ i : I, distI i i = 0)
    (hd_symm : ∀ i j : I, distI i j = distI j i)
    (hd_tri : ∀ i j k : I, distI i k ≤ distI i j + distI j k)
    (hrange : ∀ i j : I, 1 < distI i j → H_full i j = 0)
    (hsep : ∀ u w : I, distI w u ≤ 1 → L_sep ≤ distI (σ u) w)
    (hnbr_card : ∀ u : I, (nbr u).card ≤ N_nb)
    (hnbr_out : ∀ u w : I, w ∉ nbr u → w ≠ u ∧ H_full w u = 0) :
    |∫ t in (0 : ℝ)..1,
        ∑ u : I, ∑ w : I,
          ((t • H_full + (1 - t) • (c_hi • (1 : Matrix I I ℝ)))⁻¹) (σ u) w *
            (H_full - c_hi • (1 : Matrix I I ℝ)) w u| ≤
      (Fintype.card I : ℝ) *
        ((2 * (N_nb : ℝ) * c_hi / c_lo) * Real.exp (-κ * (L_sep : ℝ))) := by
  have hc_hi_nn : 0 ≤ c_hi := hc_lo.le.trans hle_c
  have hD_apply : ∀ w u : I,
      (H_full - c_hi • (1 : Matrix I I ℝ)) w u =
        H_full w u - c_hi * (1 : Matrix I I ℝ) w u := fun w u ↦ by
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hDiff_range : ∀ w u : I, 1 < distI w u →
      (H_full - c_hi • (1 : Matrix I I ℝ)) w u = 0 := fun w u hgt ↦ by
    have hne : w ≠ u := fun h ↦ by subst h; rw [hd_self] at hgt; omega
    rw [hD_apply, hrange w u hgt, Matrix.one_apply_ne hne, mul_zero, sub_zero]
  have hDiff_zero_out : ∀ u w : I, w ∉ nbr u →
      (H_full - c_hi • (1 : Matrix I I ℝ)) w u = 0 := fun u w hnot ↦ by
    obtain ⟨hne, hz⟩ := hnbr_out u w hnot
    rw [hD_apply, hz, Matrix.one_apply_ne hne, mul_zero, sub_zero]
  have hDiff_entry_le : ∀ w u : I,
      |(H_full - c_hi • (1 : Matrix I I ℝ)) w u| ≤ c_hi := by
    intro w u
    let B : Matrix I I ℝ := c_hi • (1 : Matrix I I ℝ) - H_full
    have hB_apply : ∀ i j : I,
        B i j = c_hi * (1 : Matrix I I ℝ) i j - H_full i j := fun i j ↦ by
      change (c_hi • (1 : Matrix I I ℝ) - H_full) i j = _
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hneg : (H_full - c_hi • (1 : Matrix I I ℝ)) w u = -B w u := by
      rw [hD_apply, hB_apply]; ring
    have hqB : ∀ v : I → ℝ,
        quadFormMat B v = c_hi * (∑ i, (v i) ^ 2) - quadFormMat H_full v := fun v ↦ by
      unfold quadFormMat
      simp_rw [hB_apply]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hone : c_hi * (v i) ^ 2 =
          ∑ j : I, v i * (c_hi * (1 : Matrix I I ℝ) i j) * v j := by
        rw [Finset.sum_eq_single i]
        · rw [Matrix.one_apply_eq]; ring
        · intro j _ hj; rw [Matrix.one_apply_ne (Ne.symm hj)]; ring
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hone, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hneg, abs_neg]
    refine psd_entry_abs_le_upper_fcsi
      (fun i j ↦ by
        rw [hB_apply, hB_apply, hHf_sym i j]
        by_cases hij : i = j
        · subst hij; rfl
        · rw [Matrix.one_apply_ne (Ne.symm hij), Matrix.one_apply_ne hij])
      (fun v ↦ by rw [hqB v]; linarith [hub_f v])
      (fun v ↦ by
        rw [hqB v]
        have hnn : 0 ≤ c_lo * ∑ i, (v i) ^ 2 :=
          mul_nonneg hc_lo.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith [hco_f v])
      w u
  set B_pt : ℝ :=
    (Fintype.card I : ℝ) * ((2 * (N_nb : ℝ) * c_hi / c_lo) * Real.exp (-κ * (L_sep : ℝ)))
  have hpt_bound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖∑ u : I, ∑ w : I,
        ((t • H_full + (1 - t) • (c_hi • (1 : Matrix I I ℝ)))⁻¹) (σ u) w *
          (H_full - c_hi • (1 : Matrix I I ℝ)) w u‖ ≤ B_pt := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    let Hf_t : Matrix I I ℝ := t • H_full + (1 - t) • (c_hi • (1 : Matrix I I ℝ))
    have hHft_apply : ∀ i j : I,
        Hf_t i j = t * H_full i j + (1 - t) * (c_hi * (1 : Matrix I I ℝ) i j) := fun i j ↦ by
      change (t • H_full + (1 - t) • (c_hi • (1 : Matrix I I ℝ))) i j = _
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
    let c_lo_t : ℝ := t * c_lo + (1 - t) * c_hi
    have hclo_le_t : c_lo ≤ c_lo_t := by dsimp [c_lo_t]; nlinarith [ht_icc.1, ht_icc.2, hle_c]
    have hclot_pos : 0 < c_lo_t := lt_of_lt_of_le hc_lo hclo_le_t
    have hHft_symm : ∀ i j : I, Hf_t i j = Hf_t j i := fun i j ↦ by
      rw [hHft_apply, hHft_apply, hHf_sym j i]
      by_cases hij : i = j
      · subst hij; rfl
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
    have hHft_quad : ∀ v : I → ℝ,
        quadFormMat Hf_t v = t * quadFormMat H_full v + (1 - t) * c_hi * (∑ i, (v i) ^ 2) := by
      intro v
      unfold quadFormMat
      simp_rw [hHft_apply]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hone : (1 - t) * c_hi * (v i) ^ 2 =
          ∑ j : I, v i * ((1 - t) * (c_hi * (1 : Matrix I I ℝ) i j)) * v j := by
        rw [Finset.sum_eq_single i]
        · rw [Matrix.one_apply_eq]; ring
        · intro j _ hj; rw [Matrix.one_apply_ne (Ne.symm hj)]; ring
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hone, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hco_t : ∀ v : I → ℝ, c_lo_t * (∑ i, (v i) ^ 2) ≤ quadFormMat Hf_t v := fun v ↦ by
      rw [hHft_quad v]
      have h1 := mul_le_mul_of_nonneg_left (hco_f v) ht_icc.1
      dsimp [c_lo_t]; linarith
    have hub_t : ∀ v : I → ℝ, quadFormMat Hf_t v ≤ c_hi * (∑ i, (v i) ^ 2) := fun v ↦ by
      rw [hHft_quad v]
      have h1 := mul_le_mul_of_nonneg_left (hub_f v) ht_icc.1
      have hnn : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [ht_icc.2]
    have hrange_t : ∀ i j : I, 1 < distI i j → Hf_t i j = 0 := fun i j hgt ↦ by
      have hne : i ≠ j := fun h ↦ by subst h; rw [hd_self] at hgt; omega
      rw [hHft_apply, hrange i j hgt, Matrix.one_apply_ne hne]
      ring
    have hcosh_cond : (Real.cosh κ - 1) * (c_hi - c_lo_t) ≤ 2 * (c_lo_t - c_lo / 2) := by
      have hwid : c_hi - c_lo_t = t * (c_hi - c_lo) := by dsimp [c_lo_t]; ring
      have hcsh_nn : 0 ≤ Real.cosh κ - 1 := by linarith [Real.one_le_cosh κ]
      have hcd_nn : 0 ≤ c_hi - c_lo := sub_nonneg.mpr hle_c
      have hle1 : (Real.cosh κ - 1) * (c_hi - c_lo_t) ≤ (Real.cosh κ - 1) * (c_hi - c_lo) := by
        rw [hwid]; nlinarith [ht_icc.2]
      linarith [hcosh_base, hclo_le_t]
    obtain ⟨_, hinv_dec⟩ := symm_natDist_range_one_inv_exp_decay
      distI hd_self hd_symm hd_tri Hf_t hHft_symm
      hclot_pos (half_pos hc_lo) ((half_le_self hc_lo.le).trans hclo_le_t) hκ.le
      hco_t hub_t hrange_t hcosh_cond
    have hinv_pre : (1 : ℝ) / (c_lo / 2) = 2 / c_lo := by field_simp [hc_lo.ne']
    have hinner_u : ∀ u : I,
        |∑ w : I, Hf_t⁻¹ (σ u) w * (H_full - c_hi • (1 : Matrix I I ℝ)) w u| ≤
          (2 * (N_nb : ℝ) * c_hi / c_lo) * Real.exp (-κ * (L_sep : ℝ)) := by
      intro u
      have hsub_sum : (∑ w : I, Hf_t⁻¹ (σ u) w * (H_full - c_hi • (1 : Matrix I I ℝ)) w u) =
          ∑ w ∈ nbr u, Hf_t⁻¹ (σ u) w * (H_full - c_hi • (1 : Matrix I I ℝ)) w u := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun w _ hw_not ↦ by
          rw [hDiff_zero_out u w hw_not, mul_zero]
      rw [hsub_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_w : ∀ w ∈ nbr u,
          |Hf_t⁻¹ (σ u) w * (H_full - c_hi • (1 : Matrix I I ℝ)) w u| ≤
            (2 * c_hi / c_lo) * Real.exp (-κ * (L_sep : ℝ)) := by
        intro w _
        by_cases hgt : 1 < distI w u
        · rw [hDiff_range w u hgt, mul_zero, abs_zero]
          positivity
        · have hsep_uw : L_sep ≤ distI (σ u) w := hsep u w (Nat.le_of_not_lt hgt)
          have hsep_r : (L_sep : ℝ) ≤ (distI (σ u) w : ℝ) := by exact_mod_cast hsep_uw
          have hexp_le : Real.exp (-κ * (distI (σ u) w : ℝ)) ≤ Real.exp (-κ * (L_sep : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith [hκ, hsep_r])
          have hd1 := hinv_dec (σ u) w
          rw [hinv_pre] at hd1
          rw [abs_mul]
          calc |Hf_t⁻¹ (σ u) w| * |(H_full - c_hi • (1 : Matrix I I ℝ)) w u|
              ≤ ((2 / c_lo) * Real.exp (-κ * (L_sep : ℝ))) * c_hi :=
                mul_le_mul
                  (hd1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
                  (hDiff_entry_le w u) (abs_nonneg _) (by positivity)
            _ = (2 * c_hi / c_lo) * Real.exp (-κ * (L_sep : ℝ)) := by ring
      calc ∑ w ∈ nbr u, |Hf_t⁻¹ (σ u) w * (H_full - c_hi • (1 : Matrix I I ℝ)) w u|
          ≤ ∑ _w ∈ nbr u, ((2 * c_hi / c_lo) * Real.exp (-κ * (L_sep : ℝ))) :=
            Finset.sum_le_sum hterm_w
        _ = ((nbr u).card : ℝ) * ((2 * c_hi / c_lo) * Real.exp (-κ * (L_sep : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N_nb : ℝ) * ((2 * c_hi / c_lo) * Real.exp (-κ * (L_sep : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnbr_card u) (by positivity)
        _ = (2 * (N_nb : ℝ) * c_hi / c_lo) * Real.exp (-κ * (L_sep : ℝ)) := by ring
    rw [Real.norm_eq_abs]
    calc |∑ u : I, ∑ w : I, Hf_t⁻¹ (σ u) w * (H_full - c_hi • (1 : Matrix I I ℝ)) w u|
        ≤ ∑ u : I, |∑ w : I, Hf_t⁻¹ (σ u) w * (H_full - c_hi • (1 : Matrix I I ℝ)) w u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : I, ((2 * (N_nb : ℝ) * c_hi / c_lo) * Real.exp (-κ * (L_sep : ℝ))) :=
          Finset.sum_le_sum fun u _ ↦ hinner_u u
      _ = B_pt := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hint_abs := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bound
  simpa only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] using hint_abs

/-- **`FCSI1c` (`sharp_doubled_cover_nonTreeHess_log_det_diff_le`):**
    Upgrades `IntraBlockFibreWeld4D.doubled_cover_nonTreeHess_log_det_diff_le` on `boxHalf4D L_c`
    vs `boxFull4D L_c` (`3 ≤ L_c`, `0 < a`, `0 < β`, `0 ≤ m`) from `nonTreeContractionFactor a` to
    the square-root Demko–Moss–Smith rate `sharpNonTreeCTRate a` (`≥ 1 / 300` at `aBlockUV = 8`,
    `> 4.8 × 10 ^ 5 ×` faster). -/
theorem sharp_doubled_cover_nonTreeHess_log_det_diff_le
    {L_c : ℕ} [NeZero L_c] (hLc : 3 ≤ L_c) (d_G : ℕ)
    {a β m : ℝ} (ha : 0 < a) (hβ : 0 < β) (hm : 0 ≤ m) :
    0 < multidimGaussZ (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1) ∧
    0 < multidimGaussZ (β • nonTreeHessMat (boxFull4D L_c) a + m • 1) ∧
    |(d_G : ℝ) *
        (2 * Real.log (multidimGaussZ (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1)) -
          Real.log (multidimGaussZ (β • nonTreeHessMat (boxFull4D L_c) a + m • 1)))| ≤
      (d_G : ℝ) *
        (3200000 * (β * sharpNonTreeUpperConst a + m) /
          (β * sharpNonTreeCoercivityConst a + m)) *
        (L_c : ℝ) ^ 4 * Real.exp (-sharpNonTreeCTRate a * ((L_c - 1 : ℕ) : ℝ)) := by
  let H_half : Matrix (Site4D (boxHalf4D L_c) × CellNonTreeIdx)
      (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ℝ :=
    β • nonTreeHessMat (boxHalf4D L_c) a + m • 1
  let H_full : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
      (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ :=
    β • nonTreeHessMat (boxFull4D L_c) a + m • 1
  let c_lo : ℝ := β * sharpNonTreeCoercivityConst a + m
  let c_hi : ℝ := β * sharpNonTreeUpperConst a + m
  have hc0_pos : 0 < sharpNonTreeCoercivityConst a := lt_min (by norm_num) (by linarith)
  have hc0_lt_hi0 : sharpNonTreeCoercivityConst a < sharpNonTreeUpperConst a := by
    have hc : sharpNonTreeCoercivityConst a ≤ 1 / 364 := min_le_left _ _
    unfold sharpNonTreeUpperConst; linarith
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  have hle_c : c_lo ≤ c_hi := by dsimp [c_lo, c_hi]; nlinarith
  have hsym_N : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (i j : Site4D N × CellNonTreeIdx),
      (β • nonTreeHessMat N a + m • (1 : Matrix (Site4D N × CellNonTreeIdx)
          (Site4D N × CellNonTreeIdx) ℝ)) j i =
        (β • nonTreeHessMat N a + m • 1) i j := fun N _ i j ↦ by
    have hb : nonTreeHessMat N a j i = nonTreeHessMat N a i j := by
      unfold nonTreeHessMat nonTreeCellTerm
      simp only [Matrix.of_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hb]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [Matrix.one_apply_ne (Ne.symm hij), Matrix.one_apply_ne hij]
  have hQh_herm : H_half.IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ hsym_N (boxHalf4D L_c) i j
  have hQf_herm : H_full.IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ hsym_N (boxFull4D L_c) i j
  have hquad_N : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (v : Site4D N × CellNonTreeIdx → ℝ),
      quadFormMat (β • nonTreeHessMat N a + m • 1) v =
        β * quadFormMat (nonTreeHessMat N a) v + m * (∑ i, (v i) ^ 2) := fun N _ v ↦ by
    unfold quadFormMat
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hone : (∑ j, m * (v i * (1 : Matrix _ _ ℝ) i j * v j)) = m * (v i) ^ 2 := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
        (fun hm' ↦ absurd (Finset.mem_univ i) hm')]
      simp [sq]
    rw [← hone, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hco_h : ∀ v : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ,
      c_lo * (∑ i, (v i) ^ 2) ≤ quadFormMat H_half v := fun v ↦ by
    rw [hquad_N (boxHalf4D L_c) v]
    have h1 := mul_le_mul_of_nonneg_left (quadFormMat_nonTreeHessMat_ge_sharpCoercivity ha v) hβ.le
    dsimp [c_lo]; linarith
  have hco_f : ∀ v : Site4D (boxFull4D L_c) × CellNonTreeIdx → ℝ,
      c_lo * (∑ i, (v i) ^ 2) ≤ quadFormMat H_full v := fun v ↦ by
    rw [hquad_N (boxFull4D L_c) v]
    have h1 := mul_le_mul_of_nonneg_left (quadFormMat_nonTreeHessMat_ge_sharpCoercivity ha v) hβ.le
    dsimp [c_lo]; linarith
  have hub_f : ∀ v : Site4D (boxFull4D L_c) × CellNonTreeIdx → ℝ,
      quadFormMat H_full v ≤ c_hi * (∑ i, (v i) ^ 2) := fun v ↦ by
    rw [hquad_N (boxFull4D L_c) v]
    have h1 := mul_le_mul_of_nonneg_left (quadFormMat_nonTreeHessMat_le_sharpUpper ha.le v) hβ.le
    dsimp [c_hi]; linarith
  have hcard_if : Fintype.card (Site4D (boxFull4D L_c) × CellNonTreeIdx) =
      2 * Fintype.card (Site4D (boxHalf4D L_c) × CellNonTreeIdx) := by
    rw [← Fintype.card_congr (sheetCellEquiv_fcsi L_c), Fintype.card_prod, Fintype.card_bool]
  obtain ⟨hzh_pos, hzf_pos, hswap_eq⟩ := gaussian_multidim_swap_ratio_eq_log_det_diff
    hcard_if H_half hQh_herm H_full hQf_herm hc_lo_pos hco_h hco_f
  have hdeck : ∀ u w : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      H_full (deckShiftFull L_c u) (deckShiftFull L_c w) = H_full u w := by
    intro u w
    let v_d : Site4D (boxFull4D L_c) :=
      Function.update 0 0 (L_c : ZMod (boxFull4D L_c 0))
    have hsh_eq : ∀ z : Site4D (boxFull4D L_c) × CellNonTreeIdx,
        deckShiftFull L_c z = (z.1 + v_d, z.2) := fun ⟨x, k⟩ ↦ by
      apply Prod.ext
      · funext μ
        by_cases hμ : μ = 0
        · subst hμ
          change Function.update x 0 (x 0 + (L_c : ZMod (boxFull4D L_c 0))) 0 = x 0 + v_d 0
          dsimp only [v_d]
          rw [Function.update_self, Function.update_self]
        · change Function.update x 0 (x 0 + (L_c : ZMod (boxFull4D L_c 0))) μ = x μ + v_d μ
          dsimp only [v_d]
          rw [Function.update_of_ne hμ, Function.update_of_ne hμ, Pi.zero_apply, add_zero]
      · rfl
    rw [hsh_eq u, hsh_eq w]
    change β * nonTreeHessMat (boxFull4D L_c) a (u.1 + v_d, u.2) (w.1 + v_d, w.2) +
        m * (1 : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
          (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ) (u.1 + v_d, u.2) (w.1 + v_d, w.2) =
      β * nonTreeHessMat (boxFull4D L_c) a u w +
        m * (1 : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
          (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ) u w
    rw [nonTreeHessMat_shift_inv_fcsi a v_d u w]
    congr 2
    by_cases huw : u = w
    · subst huw; simp
    · have hne : (u.1 + v_d, u.2) ≠ (w.1 + v_d, w.2) := fun h ↦
        huw (Prod.ext (add_right_cancel (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne huw]
  have hHf_sym : ∀ u w : Site4D (boxFull4D L_c) × CellNonTreeIdx, H_full w u = H_full u w :=
    fun u w ↦ hsym_N (boxFull4D L_c) u w
  have hf0_eq : ∀ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
      sheetCellEquiv_fcsi L_c (false, p) = (liftSheet0 p.1, p.2) := fun _ ↦ rfl
  have hf1_eq : ∀ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
      sheetCellEquiv_fcsi L_c (true, p) = (liftSheet1 p.1, p.2) := fun _ ↦ rfl
  have hfold : ∀ p q : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
      H_half p q =
        H_full (liftSheet0 p.1, p.2) (liftSheet0 q.1, q.2) +
          H_full (liftSheet0 p.1, p.2) (liftSheet1 q.1, q.2) := by
    let H_even : Matrix (Site4D (boxHalf4D L_c) × CellNonTreeIdx)
        (Site4D (boxHalf4D L_c) × CellNonTreeIdx) ℝ := Matrix.of fun p q ↦
      H_full (liftSheet0 p.1, p.2) (liftSheet0 q.1, q.2) +
        H_full (liftSheet0 p.1, p.2) (liftSheet1 q.1, q.2)
    have hHe_sym : ∀ p q : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
        H_even q p = H_even p q := fun p q ↦ by
      simp only [H_even, Matrix.of_apply]
      rw [hHf_sym (liftSheet0 p.1, p.2) (liftSheet0 q.1, q.2)]
      have hcr : H_full (liftSheet0 q.1, q.2) (liftSheet1 p.1, p.2) =
          H_full (liftSheet0 p.1, p.2) (liftSheet1 q.1, q.2) := by
        rw [hHf_sym]
        have hd := hdeck (sheetCellEquiv_fcsi L_c (false, p)) (sheetCellEquiv_fcsi L_c (true, q))
        rw [deckShiftFull_sheetCellEquiv_fcsi, deckShiftFull_sheetCellEquiv_fcsi] at hd
        simp only [Bool.not_false, Bool.not_true, hf0_eq, hf1_eq] at hd
        exact hd
      rw [hcr]
    have hquad_eq : ∀ φ : Site4D (boxHalf4D L_c) × CellNonTreeIdx → ℝ,
        quadFormMat H_half φ = quadFormMat H_even φ := fun φ ↦ by
      let φ_p : Site4D (boxFull4D L_c) × CellNonTreeIdx → ℝ := fun u ↦ φ (coverSite4D u.1, u.2)
      have h0 : ∀ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
          φ_p (sheetCellEquiv_fcsi L_c (false, p)) = φ p := fun p ↦ by
        change φ (coverSite4D (liftSheet0 p.1), p.2) = φ p
        rw [coverSite4D_liftSheet0]
      have h1 : ∀ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
          φ_p (sheetCellEquiv_fcsi L_c (true, p)) = φ p := fun p ↦ by
        change φ (coverSite4D (liftSheet1 p.1), p.2) = φ p
        rw [coverSite4D_liftSheet1]
      have hp_norm : (∑ u : Site4D (boxFull4D L_c) × CellNonTreeIdx, (φ_p u) ^ 2) =
          2 * ∑ p : Site4D (boxHalf4D L_c) × CellNonTreeIdx, (φ p) ^ 2 := by
        rw [← Equiv.sum_comp (sheetCellEquiv_fcsi L_c), Fintype.sum_prod_type, Fintype.sum_bool]
        simp_rw [h0, h1]; ring
      have hpull_full : quadFormMat H_full φ_p = 2 * quadFormMat H_half φ := by
        rw [hquad_N (boxFull4D L_c) φ_p, hquad_N (boxHalf4D L_c) φ,
          quadFormMat_nonTreeHessMat_pullback_two_mul_fcsi a φ, hp_norm]
        ring
      have hpull_even : quadFormMat H_full φ_p = 2 * quadFormMat H_even φ := by
        unfold quadFormMat
        rw [← Equiv.sum_comp (sheetCellEquiv_fcsi L_c), Fintype.sum_prod_type, Fintype.sum_bool]
        have hrow : ∀ (b : Bool) (p : Site4D (boxHalf4D L_c) × CellNonTreeIdx),
            (∑ w : Site4D (boxFull4D L_c) × CellNonTreeIdx,
                φ_p (sheetCellEquiv_fcsi L_c (b, p)) *
                H_full (sheetCellEquiv_fcsi L_c (b, p)) w * φ_p w) =
              ∑ q : Site4D (boxHalf4D L_c) × CellNonTreeIdx,
                φ p * H_even p q * φ q := fun b p ↦ by
          rw [← Equiv.sum_comp (sheetCellEquiv_fcsi L_c), Fintype.sum_prod_type,
            Fintype.sum_bool, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          cases b
          · rw [h0 p, h0 q, h1 q, hf0_eq p, hf0_eq q, hf1_eq q]
            simp only [H_even, Matrix.of_apply]
            ring
          · rw [h1 p, h0 q, h1 q]
            have h10 := hdeck (sheetCellEquiv_fcsi L_c (false, p))
              (sheetCellEquiv_fcsi L_c (true, q))
            have h11 := hdeck (sheetCellEquiv_fcsi L_c (false, p))
              (sheetCellEquiv_fcsi L_c (false, q))
            rw [deckShiftFull_sheetCellEquiv_fcsi, deckShiftFull_sheetCellEquiv_fcsi] at h10 h11
            simp only [Bool.not_false, Bool.not_true] at h10 h11
            rw [h10, h11, hf0_eq p, hf0_eq q, hf1_eq q]
            simp only [H_even, Matrix.of_apply]
            ring
        rw [Finset.sum_congr rfl fun p _ ↦ hrow false p,
          Finset.sum_congr rfl fun p _ ↦ hrow true p]
        ring
      linarith
    have hmat_eq := symmetric_eq_of_quadFormMat_eq_fcsi
      (fun p q ↦ hsym_N (boxHalf4D L_c) p q) hHe_sym hquad_eq
    intro p q
    exact congrFun (congrFun hmat_eq p) q
  obtain ⟨_, _, htr_int⟩ := deck_even_odd_log_det_eq_trace_integral
    H_half H_full hQf_herm hc_lo_pos hle_c hco_f hub_f hdeck hfold
  refine ⟨hzh_pos, hzf_pos, ?_⟩
  have hd_self : ∀ u : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      timeDistFull_fcsi L_c u u = 0 := fun u ↦ by
    unfold timeDistFull_fcsi torusTimeDist; rw [Nat.dist_self]; simp
  have hd_symm : ∀ u w : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      timeDistFull_fcsi L_c u w = timeDistFull_fcsi L_c w u := fun u w ↦ by
    unfold timeDistFull_fcsi torusTimeDist; rw [Nat.dist_comm]
  have hd_tri : ∀ u w z : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      timeDistFull_fcsi L_c u z ≤ timeDistFull_fcsi L_c u w + timeDistFull_fcsi L_c w z :=
    fun u w z ↦ DressedDobrushinColdBase4D.torusTimeDist_triangle
      (by simpa [boxFull4D] using ZMod.val_lt (u.1 0))
      (by simpa [boxFull4D] using ZMod.val_lt (w.1 0))
      (by simpa [boxFull4D] using ZMod.val_lt (z.1 0))
  have hd_deck : ∀ u : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      timeDistFull_fcsi L_c (deckShiftFull L_c u) u = L_c := fun u ↦ by
    unfold timeDistFull_fcsi deckShiftFull torusTimeDist
    dsimp only
    rw [Function.update_self]
    let x0 : ℕ := (u.1 0).val
    have hx0 : x0 < 2 * L_c := by
      simpa [x0, boxFull4D] using ZMod.val_lt (u.1 0)
    by_cases hlt : x0 < L_c
    · have hv : (u.1 0 + (L_c : ZMod (boxFull4D L_c 0))).val = x0 + L_c := by
        rw [← ZMod.natCast_zmod_val (u.1 0), ← Nat.cast_add]
        refine ZMod.val_natCast_of_lt ?_
        change x0 + L_c < 2 * L_c
        omega
      rw [hv]
      have hdist : Nat.dist (x0 + L_c) x0 = L_c := by unfold Nat.dist; omega
      rw [hdist]; omega
    · have hv : (u.1 0 + (L_c : ZMod (boxFull4D L_c 0))).val = x0 - L_c := by
        have heq_n : x0 + L_c = (x0 - L_c) + boxFull4D L_c 0 := by
          change x0 + L_c = (x0 - L_c) + 2 * L_c; omega
        rw [← ZMod.natCast_zmod_val (u.1 0), ← Nat.cast_add, heq_n, Nat.cast_add,
          ZMod.natCast_self, add_zero]
        refine ZMod.val_natCast_of_lt ?_
        change x0 - L_c < 2 * L_c
        omega
      rw [hv]
      have hdist : Nat.dist (x0 - L_c) x0 = L_c := by unfold Nat.dist; omega
      rw [hdist]; omega
  have hH_apply : ∀ i j : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      H_full i j = β * nonTreeHessMat (boxFull4D L_c) a i j +
        m * (1 : Matrix (Site4D (boxFull4D L_c) × CellNonTreeIdx)
          (Site4D (boxFull4D L_c) × CellNonTreeIdx) ℝ) i j := fun i j ↦ by
    change (β • nonTreeHessMat (boxFull4D L_c) a + m • 1) i j = _
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hrange_f : ∀ i j : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      1 < timeDistFull_fcsi L_c i j → H_full i j = 0 := fun i j hgt ↦ by
    have hne : i ≠ j := fun h ↦ by subst h; rw [hd_self] at hgt; omega
    have hgt_cell : (1 : ℝ) < cellInfDist (boxFull4D L_c) i j := by
      unfold cellInfDist
      have hle_sup : timeDistFull_fcsi L_c i j ≤
          Finset.univ.sup (fun μ : Fin 4 ↦
            cyclicCoordDist (boxFull4D L_c μ) (i.1 μ).val (j.1 μ).val) :=
        Finset.le_sup (f := fun μ : Fin 4 ↦
          cyclicCoordDist (boxFull4D L_c μ) (i.1 μ).val (j.1 μ).val) (Finset.mem_univ (0 : Fin 4))
      exact_mod_cast lt_of_lt_of_le hgt hle_sup
    rw [hH_apply, nonTreeHessMat_range_one a i j hgt_cell, Matrix.one_apply_ne hne]
    ring
  have hbox_ge3 : ∀ μ : Fin 4, 3 ≤ boxFull4D L_c μ := fun μ ↦ by
    fin_cases μ <;> (dsimp [boxFull4D]; omega)
  have hnbr_out_f : ∀ u w : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      w ∉ nbrSet_fcsi u → w ≠ u ∧ H_full w u = 0 := fun u w hnot ↦ by
    obtain ⟨hwu_ne, hgt_cell⟩ := notMem_nbrSet_fcsi_implies_far hnot
    refine ⟨hwu_ne, ?_⟩
    rw [hH_apply, nonTreeHessMat_range_one a w u hgt_cell, Matrix.one_apply_ne hwu_ne]
    ring
  have hsep_f : ∀ u w : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      timeDistFull_fcsi L_c w u ≤ 1 →
        L_c - 1 ≤ timeDistFull_fcsi L_c (deckShiftFull L_c u) w := fun u w hle1 ↦ by
    have htri := hd_tri (deckShiftFull L_c u) w u
    rw [hd_deck u] at htri
    omega
  have hcosh_base : (Real.cosh (sharpNonTreeCTRate a) - 1) * (c_hi - c_lo) ≤
      2 * (c_lo - c_lo / 2) := by
    have hbase := mul_le_mul_of_nonneg_left
      (half_dms_cosh_cond_fcsi hc0_pos hc0_lt_hi0) hβ.le
    have hwid : c_hi - c_lo =
        β * (sharpNonTreeUpperConst a - sharpNonTreeCoercivityConst a) := by
      dsimp [c_lo, c_hi]; ring
    have heq_r : (Real.cosh (sharpNonTreeCTRate a) - 1) * (c_hi - c_lo) =
        β * ((Real.cosh ((1 / 2 : ℝ) * demkoMossSmithRate
          (sharpNonTreeCoercivityConst a) (sharpNonTreeUpperConst a)) - 1) *
          (sharpNonTreeUpperConst a - sharpNonTreeCoercivityConst a)) := by
      rw [hwid]; unfold sharpNonTreeCTRate; ring
    have hclo_def : β * sharpNonTreeCoercivityConst a + m = c_lo := rfl
    linarith [hbase, heq_r, hm, hclo_def]
  have hint_abs := deck_resolvent_trace_integral_abs_le_fcsi
    H_full (deckShiftFull L_c) (timeDistFull_fcsi L_c) nbrSet_fcsi
    hc_lo_pos hle_c (sharpNonTreeCTRate_pos ha) hcosh_base
    hHf_sym hco_f hub_f hd_self hd_symm hd_tri hrange_f hsep_f
    (card_nbrSet_fcsi_le hbox_ge3) hnbr_out_f
  have hcard_full : (Fintype.card (Site4D (boxFull4D L_c) × CellNonTreeIdx) : ℝ) =
      784 * (L_c : ℝ) ^ 4 := by
    have hc : Fintype.card (Site4D (boxFull4D L_c) × CellNonTreeIdx) = 784 * L_c ^ 4 := by
      rw [Fintype.card_prod, Fintype.card_pi, Fin.prod_univ_four, ZMod.card, ZMod.card,
        ZMod.card, ZMod.card, card_cellNonTreeIdx.1]
      dsimp [boxFull4D]; ring
    exact_mod_cast hc
  rw [hcard_full] at hint_abs
  have habs_pre : ∀ x : ℝ, |(d_G : ℝ) * (-(1 / 2 : ℝ) * x)| =
      (d_G : ℝ) * ((1 / 2 : ℝ) * |x|) := fun x ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d_G), abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hlhs_eq : |(d_G : ℝ) *
      (2 * Real.log (multidimGaussZ H_half) - Real.log (multidimGaussZ H_full))| =
      (d_G : ℝ) * ((1 / 2 : ℝ) * |2 * Real.log H_half.det - Real.log H_full.det|) := by
    have h1 : 2 * Real.log (multidimGaussZ H_half) - Real.log (multidimGaussZ H_full) =
        -(1 / 2 : ℝ) * (2 * Real.log H_half.det - Real.log H_full.det) := by
      rw [hswap_eq]; ring
    rw [h1, habs_pre]
  change |(d_G : ℝ) * (2 * Real.log (multidimGaussZ H_half) - Real.log (multidimGaussZ H_full))| ≤ _
  rw [hlhs_eq, congrArg abs htr_int]
  have hc_hi_nn : 0 ≤ c_hi := hc_lo_pos.le.trans hle_c
  have hnum_le : (1 / 2 : ℝ) *
      ((784 * (L_c : ℝ) ^ 4) * ((2 * (3969 : ℝ) * c_hi / c_lo) *
        Real.exp (-sharpNonTreeCTRate a * ((L_c - 1 : ℕ) : ℝ)))) ≤
      (3200000 * c_hi / c_lo) * (L_c : ℝ) ^ 4 *
        Real.exp (-sharpNonTreeCTRate a * ((L_c - 1 : ℕ) : ℝ)) := by
    have hfac : 0 ≤ (c_hi / c_lo) * (L_c : ℝ) ^ 4 *
        Real.exp (-sharpNonTreeCTRate a * ((L_c - 1 : ℕ) : ℝ)) := by positivity
    have heq_l : (1 / 2 : ℝ) *
        ((784 * (L_c : ℝ) ^ 4) * ((2 * (3969 : ℝ) * c_hi / c_lo) *
          Real.exp (-sharpNonTreeCTRate a * ((L_c - 1 : ℕ) : ℝ)))) =
        3111696 * ((c_hi / c_lo) * (L_c : ℝ) ^ 4 *
          Real.exp (-sharpNonTreeCTRate a * ((L_c - 1 : ℕ) : ℝ))) := by ring
    have heq_r : (3200000 * c_hi / c_lo) * (L_c : ℝ) ^ 4 *
          Real.exp (-sharpNonTreeCTRate a * ((L_c - 1 : ℕ) : ℝ)) =
        3200000 * ((c_hi / c_lo) * (L_c : ℝ) ^ 4 *
          Real.exp (-sharpNonTreeCTRate a * ((L_c - 1 : ℕ) : ℝ))) := by ring
    rw [heq_l, heq_r]
    linarith [hfac]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hint_abs (by norm_num)).trans hnum_le)
    (Nat.cast_nonneg d_G)).trans_eq (by dsimp [c_hi, c_lo]; ring)
/-! ## Section 2 (`FCSI2`): Shrinking-`r_w` Exterior Floor, Saddle Pullback & Wire Laplace -/

/-- **`FCSI2a` (`faithful_exterior_expBall_quadratic_floor`):**
    Combines `FCBM2c` (`faithful_peierls_deficit_floor_outside_expBall`) outside
    `haarChartRadius H hCl` with `expEucl_biLipschitz_tenth` on the annulus inside
    `haarChartRadius H hCl` to yield an explicit radius `0 < r_ext ≤ haarChartRadius H hCl` such
    that for **every** shrinking `0 < r_w ≤ r_ext` and `g : G`,
    `faithfulOnto F g ∉ expBall H hCl r_w → (1 / 8) * r_w ^ 2 ≤ (d : ℝ) - F.wilsonPlaq g`. -/
theorem faithful_exterior_expBall_quadratic_floor
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    ∃ r_ext : ℝ, 0 < r_ext ∧ r_ext ≤ haarChartRadius H hCl ∧
      ∀ {r_w : ℝ}, 0 < r_w → r_w ≤ r_ext →
        ∀ g : G, faithfulOnto F g ∉ expBall H hCl r_w →
          (1 / 8 : ℝ) * r_w ^ 2 ≤ (d : ℝ) - F.wilsonPlaq g := by
  intro H hCl
  obtain ⟨⟨δ_ext, hδ_pos, hδ_floor⟩, _⟩ :=
    faithful_peierls_deficit_floor_outside_expBall F (haarChartRadius_pos H hCl) le_rfl
  let r_ext : ℝ := min (haarChartRadius H hCl) (Real.sqrt (8 * δ_ext))
  have hr_pos : 0 < r_ext :=
    lt_min (haarChartRadius_pos H hCl) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨r_ext, hr_pos, min_le_left _ _, fun {r_w} hrw_pos hrw_le g hnot ↦ ?_⟩
  by_cases hmem0 : faithfulOnto F g ∈ expBall H hCl (haarChartRadius H hCl)
  · obtain ⟨ξ, hξ_ball, hξ_eq⟩ :=
      (expEucl_image_ball H hCl (haarChartRadius H hCl)) ▸ hmem0
    rw [Metric.mem_ball, dist_zero_right] at hξ_ball
    have hrw_norm : r_w ≤ ‖ξ‖ := le_of_not_gt fun hlt ↦
      hnot ((expEucl_image_ball H hCl r_w) ▸
        ⟨ξ, by simpa [Metric.mem_ball, dist_zero_right] using hlt, hξ_eq⟩)
    have hξ_10 : ‖ξ‖ ≤ 1 / 10 :=
      hξ_ball.le.trans (haarChartRadius_le_tenth H hCl)
    have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
      rw [norm_zero]; norm_num
    have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := ξ) (x₂ := 0) hξ_10 h0_10).1
    rw [sub_zero, expEucl_zero_mat H hCl, hξ_eq] at hlip
    have hval_ρ : ((faithfulOnto F g).1 : Matrix (Fin d) (Fin d) ℂ) = F.rep.ρ g := rfl
    rw [hval_ρ] at hlip
    have hud : (d : ℝ) - F.wilsonPlaq g = (1 / 2 : ℝ) * frobNorm (F.rep.ρ g - 1) ^ 2 := by
      rw [frobNorm_sub_rev]
      exact unitaryDefect_eq_half_frobNorm_sub_sq (repToUnitaryHom F.rep g)
    rw [hud]
    have hlb_fn : (1 / 2 : ℝ) * r_w ≤ frobNorm (F.rep.ρ g - 1) := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hlb_fn 2
    nlinarith
  · have hrw_sq : r_w ^ 2 ≤ 8 * δ_ext := by
      have hle_sqrt : r_w ≤ Real.sqrt (8 * δ_ext) := hrw_le.trans (min_le_right _ _)
      calc r_w ^ 2 ≤ (Real.sqrt (8 * δ_ext)) ^ 2 :=
            pow_le_pow_left₀ hrw_pos.le hle_sqrt 2
        _ = 8 * δ_ext := Real.sq_sqrt (by positivity)
    linarith [hδ_floor g hmem0]

lemma faithfulHomeomorph_symm_expEucl_eq_expElemFaithful
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ξ : EuclideanSpace ℝ
      (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    (faithfulHomeomorph F).symm
        (expEucl (faithfulRange F) (isClosed_faithfulRange F) ξ) =
      expElemFaithful F
        (chartToLie (faithfulRange F) (isClosed_faithfulRange F) ξ).1
        ((faithfulGaugeCarrier_lieAlg_eq_lieTangent F).symm ▸
          (chartToLie (faithfulRange F) (isClosed_faithfulRange F) ξ).2) := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  apply (bijective_faithfulOnto F).1
  have hlhs : faithfulOnto F ((faithfulHomeomorph F).symm (expEucl H hCl ξ)) =
      expEucl H hCl ξ :=
    (MulEquiv.ofBijective (faithfulOnto F) (bijective_faithfulOnto F)).apply_symm_apply _
  rw [hlhs]
  apply Subtype.ext
  apply Subtype.ext
  exact (rep_expElemFaithful F (chartToLie H hCl ξ).1 _).symm

private lemma fin_pi_expBall_eq_integral_jacobian_fcsi
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    [CompactSpace H] (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ haarChartRadius H hCl) :
    ∀ (n : ℕ) {Ψ : (Fin n → H) → ℝ}, Continuous Ψ →
      (∫ u in { u : Fin n → H | ∀ k : Fin n, u k ∈ expBall H hCl r },
          Ψ u ∂(Measure.pi fun _ : Fin n ↦ probHaar H)) =
        (haarChartConst H hCl) ^ n *
          ∫ ξ in { ξ : Fin n → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) |
              ∀ k : Fin n, ‖ξ k‖ < r },
            Ψ (fun k ↦ expEucl H hCl (ξ k)) *
              (∏ k : Fin n, jacEucl H hCl (ξ k)) ∂volume := by
  let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
  intro n
  induction n with
  | zero =>
    intro Ψ _
    have hSH : { u : Fin 0 → H | ∀ k : Fin 0, u k ∈ expBall H hCl r } = Set.univ :=
      Set.eq_univ_of_forall fun _ k ↦ Fin.elim0 k
    have hSE : { ξ : Fin 0 → E | ∀ k : Fin 0, ‖ξ k‖ < r } = Set.univ :=
      Set.eq_univ_of_forall fun _ k ↦ Fin.elim0 k
    rw [hSH, hSE, Measure.restrict_univ, Measure.restrict_univ, pow_zero, one_mul]
    have hprobH : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ probHaar H) := inferInstance
    have hprobE : IsProbabilityMeasure (volume : Measure (Fin 0 → E)) :=
      ⟨by change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure E)) Set.univ = 1; simp⟩
    have hcH : (fun u : Fin 0 → H ↦ Ψ u) = fun _ ↦ Ψ Fin.elim0 :=
      funext fun u ↦ congrArg Ψ (funext fun k ↦ Fin.elim0 k)
    have hcE : (fun ξ : Fin 0 → E ↦
        Ψ (fun k ↦ expEucl H hCl (ξ k)) * ∏ k : Fin 0, jacEucl H hCl (ξ k)) =
        fun _ ↦ Ψ Fin.elim0 :=
      funext fun ξ ↦ by
        rw [Fintype.prod_empty, mul_one]
        exact congrArg Ψ (funext fun k ↦ Fin.elim0 k)
    rw [hcH, hcE, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  | succ n ih =>
    intro Ψ hΨ
    let μH_n : Measure (Fin n → H) := Measure.pi fun _ ↦ probHaar H
    let μH_1 : Measure (Fin (n + 1) → H) := Measure.pi fun _ ↦ probHaar H
    let meH := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ H) 0).symm
    let meE := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0).symm
    have hmpH : MeasurePreserving meH ((probHaar H).prod μH_n) μH_1 :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ probHaar H) 0).symm
    have hmpE : MeasurePreserving meE
        ((volume : Measure E).prod (volume : Measure (Fin n → E)))
        (volume : Measure (Fin (n + 1) → E)) :=
      (MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ E) 0).symm
    have hmeH_cont : Continuous meH := by
      refine continuous_pi fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j
      · exact continuous_fst
      · exact (continuous_apply k).comp continuous_snd
    have hmeE_cont : Continuous meE := by
      refine continuous_pi fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j
      · exact continuous_fst
      · exact (continuous_apply k).comp continuous_snd
    let S_H1 : Set (Fin (n + 1) → H) := { u | ∀ j, u j ∈ expBall H hCl r }
    let S_Hn : Set (Fin n → H) := { u | ∀ k, u k ∈ expBall H hCl r }
    let S_E1 : Set (Fin (n + 1) → E) := { ξ | ∀ j, ‖ξ j‖ < r }
    let S_En : Set (Fin n → E) := { ξ | ∀ k, ‖ξ k‖ < r }
    have hmeas_exp : MeasurableSet (expBall H hCl r) := measurableSet_expBall H hCl hr
    have hmeas_SH1 : MeasurableSet S_H1 := by
      have heq : S_H1 = ⋂ j : Fin (n + 1), (fun u : Fin (n + 1) → H ↦ u j) ⁻¹' expBall H hCl r :=
        by ext u; simp [S_H1]
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ hmeas_exp.preimage (measurable_pi_apply j)
    have hmeas_SHn : MeasurableSet S_Hn := by
      have heq : S_Hn = ⋂ k : Fin n, (fun u : Fin n → H ↦ u k) ⁻¹' expBall H hCl r :=
        by ext u; simp [S_Hn]
      rw [heq]
      exact MeasurableSet.iInter fun k ↦ hmeas_exp.preimage (measurable_pi_apply k)
    have hmeas_SE1 : MeasurableSet S_E1 := by
      have heq : S_E1 = ⋂ j : Fin (n + 1),
          (fun ξ : Fin (n + 1) → E ↦ ξ j) ⁻¹' Metric.ball (0 : E) r := by
        ext ξ; simp [S_E1, Metric.mem_ball, dist_zero_right]
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        Metric.isOpen_ball.measurableSet.preimage (measurable_pi_apply j)
    have hmeas_SEn : MeasurableSet S_En := by
      have heq : S_En = ⋂ k : Fin n,
          (fun ξ : Fin n → E ↦ ξ k) ⁻¹' Metric.ball (0 : E) r := by
        ext ξ; simp [S_En, Metric.mem_ball, dist_zero_right]
      rw [heq]
      exact MeasurableSet.iInter fun k ↦
        Metric.isOpen_ball.measurableSet.preimage (measurable_pi_apply k)
    -- Step A: split `S_H1` along `meH : H × (Fin n → H) → (Fin (n + 1) → H)`.
    change (∫ u in S_H1, Ψ u ∂μH_1) = _
    conv_lhs =>
      rw [← integral_indicator hmeas_SH1, ← hmpH.map_eq,
        meH.measurableEmbedding.integral_map]
    have hind_H_prod : Integrable
        (fun p : H × (Fin n → H) ↦ S_H1.indicator Ψ (meH p)) ((probHaar H).prod μH_n) :=
      ((hΨ.comp hmeH_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator (hmeas_SH1.preimage meH.measurable)
    rw [MeasureTheory.integral_prod_symm _ hind_H_prod]
    have hmeH_mem : ∀ (g : H) (u : Fin n → H),
        meH (g, u) ∈ S_H1 ↔ g ∈ expBall H hCl r ∧ u ∈ S_Hn := fun g u ↦ by
      simp only [S_H1, S_Hn, Fin.forall_fin_succ]
      rfl
    have hslice_u : ∀ u : Fin n → H,
        (∫ g : H, S_H1.indicator Ψ (meH (g, u)) ∂(probHaar H)) =
          S_Hn.indicator (fun u' ↦ haarChartConst H hCl *
            ∫ x in Metric.ball (0 : E) r,
              Ψ (meH (expEucl H hCl x, u')) * jacEucl H hCl x ∂volume) u := by
      intro u
      by_cases hu : u ∈ S_Hn
      · rw [Set.indicator_of_mem hu]
        have heq_g : (fun g : H ↦ S_H1.indicator Ψ (meH (g, u))) =
            (expBall H hCl r).indicator (fun g : H ↦ Ψ (meH (g, u))) := by
          funext g
          by_cases hg : g ∈ expBall H hCl r
          · rw [Set.indicator_of_mem ((hmeH_mem g u).mpr ⟨hg, hu⟩), Set.indicator_of_mem hg]
          · rw [Set.indicator_of_notMem (fun h ↦ hg ((hmeH_mem g u).mp h).1),
              Set.indicator_of_notMem hg]
        rw [heq_g, integral_indicator hmeas_exp,
          probHaar_expBall_eq_integral_jacobian H hCl
            (show Continuous fun g : H ↦ Ψ (meH (g, u)) from
              hΨ.comp (hmeH_cont.comp (continuous_id.prodMk continuous_const))) hr0 hr,
          setIntegral_lieLebesgue_lieBall H hCl r]
        rfl
      · rw [Set.indicator_of_notMem hu]
        have hz : (fun g : H ↦ S_H1.indicator Ψ (meH (g, u))) = fun _ ↦ 0 := funext fun g ↦
          Set.indicator_of_notMem (fun h ↦ hu ((hmeH_mem g u).mp h).2) Ψ
        rw [hz, integral_zero]
    simp_rw [hslice_u]
    rw [integral_indicator hmeas_SHn, MeasureTheory.integral_const_mul]
    -- Step B: swap `u ∈ S_Hn` and `x ∈ Metric.ball 0 r` via Fubini on finite measures.
    set μB := (volume : Measure E).restrict (Metric.ball (0 : E) r)
    set μHn_sub := μH_n.restrict S_Hn
    have : IsFiniteMeasure μB := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_ball_lt_top⟩
    have : IsFiniteMeasure μHn_sub := inferInstance
    obtain ⟨MΨ, hMΨ⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ.continuousOn
    have hint_swap : Integrable
        (fun q : (Fin n → H) × E ↦ Ψ (meH (expEucl H hCl q.2, q.1)) * jacEucl H hCl q.2)
        (μHn_sub.prod μB) := by
      have hcont_q : Continuous
          (fun q : (Fin n → H) × E ↦ Ψ (meH (expEucl H hCl q.2, q.1)) * jacEucl H hCl q.2) :=
        (hΨ.comp (hmeH_cont.comp
          (((continuous_expEucl H hCl).comp continuous_snd).prodMk continuous_fst))).mul
          ((continuous_jacEucl H hCl).comp continuous_snd)
      refine Integrable.mono' (integrable_const (|MΨ| + 1)) hcont_q.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |Ψ (meH (expEucl H hCl q.2, q.1))| ≤ MΨ := by
        simpa [Real.norm_eq_abs] using hMΨ _ (Set.mem_univ _)
      have hb2 : |jacEucl H hCl q.2| ≤ 1 := by
        have hsq := haarExpJacobian_sq_le_one (chartToLie H hCl q.2)
        have habs : |jacEucl H hCl q.2| ^ 2 ≤ 1 := by rw [sq_abs]; exact hsq
        nlinarith [abs_nonneg (jacEucl H hCl q.2)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb2).trans
        (hb1.trans (by linarith [le_abs_self MΨ]))
    have hfub := MeasureTheory.integral_prod_symm
      (fun q : (Fin n → H) × E ↦ Ψ (meH (expEucl H hCl q.2, q.1)) * jacEucl H hCl q.2)
      hint_swap
    have hlhs_fub : (∫ u : Fin n → H,
        (∫ x : E, Ψ (meH (expEucl H hCl x, u)) * jacEucl H hCl x ∂μB) ∂μHn_sub) =
        ∫ x : E, (∫ u : Fin n → H,
          Ψ (meH (expEucl H hCl x, u)) * jacEucl H hCl x ∂μHn_sub) ∂μB := by
      rw [← MeasureTheory.integral_prod _ hint_swap, hfub]
    dsimp only [μB, μHn_sub] at hlhs_fub
    rw [hlhs_fub]
    have hstep_x : ∀ x : E,
        (∫ u in S_Hn, Ψ (meH (expEucl H hCl x, u)) * jacEucl H hCl x ∂μH_n) =
          (haarChartConst H hCl) ^ n *
            ∫ ξ in S_En,
              Ψ (meH (expEucl H hCl x, fun k ↦ expEucl H hCl (ξ k))) *
                (jacEucl H hCl x * ∏ k : Fin n, jacEucl H hCl (ξ k)) ∂volume := by
      intro x
      rw [MeasureTheory.integral_mul_const,
        ih (show Continuous fun u : Fin n → H ↦ Ψ (meH (expEucl H hCl x, u)) from
          hΨ.comp (hmeH_cont.comp (continuous_const.prodMk continuous_id))),
        mul_assoc, ← MeasureTheory.integral_mul_const]
      congr 1
      refine setIntegral_congr_fun hmeas_SEn fun ξ _ ↦ ?_
      ring
    simp_rw [hstep_x, MeasureTheory.integral_const_mul, ← mul_assoc, ← pow_succ']
    congr 1
    -- Step C: recombine `Metric.ball 0 r × S_En` into `S_E1` via `meE`.
    conv_rhs =>
      rw [← integral_indicator hmeas_SE1, ← hmpE.map_eq,
        meE.measurableEmbedding.integral_map]
    have hmeE_mem : ∀ (x : E) (ξ : Fin n → E),
        meE (x, ξ) ∈ S_E1 ↔ x ∈ Metric.ball (0 : E) r ∧ ξ ∈ S_En := fun x ξ ↦ by
      simp only [S_E1, S_En, Metric.mem_ball, dist_zero_right, Fin.forall_fin_succ]
      rfl
    have hint_E_prod : Integrable
        (fun p : E × (Fin n → E) ↦
          S_E1.indicator (fun η : Fin (n + 1) → E ↦
            Ψ (fun j ↦ expEucl H hCl (η j)) * ∏ j : Fin (n + 1), jacEucl H hCl (η j))
            (meE p))
        ((volume : Measure E).prod (volume : Measure (Fin n → E))) := by
      let B_prod : Set (E × (Fin n → E)) :=
        Metric.ball (0 : E) r ×ˢ (Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : E) r)
      have hB_meas : MeasurableSet B_prod :=
        Metric.isOpen_ball.measurableSet.prod
          (MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet)
      have hsub_B : meE ⁻¹' S_E1 = B_prod := by
        ext ⟨x, ξ⟩
        change meE (x, ξ) ∈ S_E1 ↔ _
        rw [hmeE_mem]
        simp [B_prod, S_En, Metric.mem_ball, dist_zero_right]
      have hfin_B : ((volume : Measure E).prod (volume : Measure (Fin n → E))) B_prod < ⊤ := by
        rw [Measure.prod_prod]
        have hpi_fin : (volume : Measure (Fin n → E))
            (Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : E) r) < ⊤ := by
          change (Measure.pi fun _ : Fin n ↦ (volume : Measure E))
            (Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : E) r) < ⊤
          rw [Measure.pi_pi]
          exact ENNReal.prod_lt_top fun _ _ ↦ measure_ball_lt_top
        exact ENNReal.mul_lt_top measure_ball_lt_top hpi_fin
      have hcont_f : Continuous (fun p : E × (Fin n → E) ↦
          Ψ (fun j ↦ expEucl H hCl (meE p j)) * ∏ j : Fin (n + 1), jacEucl H hCl (meE p j)) :=
        (hΨ.comp (continuous_pi fun j ↦
          (continuous_expEucl H hCl).comp ((continuous_apply j).comp hmeE_cont))).mul
          (continuous_finsetProd _ fun j _ ↦
            (continuous_jacEucl H hCl).comp ((continuous_apply j).comp hmeE_cont))
      have hind_eq : (fun p : E × (Fin n → E) ↦
          S_E1.indicator (fun η : Fin (n + 1) → E ↦
            Ψ (fun j ↦ expEucl H hCl (η j)) * ∏ j : Fin (n + 1), jacEucl H hCl (η j))
            (meE p)) =
          B_prod.indicator (fun p ↦
            Ψ (fun j ↦ expEucl H hCl (meE p j)) * ∏ j : Fin (n + 1), jacEucl H hCl (meE p j)) := by
        funext p
        by_cases hp : p ∈ B_prod
        · have hp' : meE p ∈ S_E1 := by rw [← Set.mem_preimage, hsub_B]; exact hp
          rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
        · have hp' : meE p ∉ S_E1 := by rw [← Set.mem_preimage, hsub_B]; exact hp
          rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
      rw [hind_eq]
      have : IsFiniteMeasure (((volume : Measure E).prod (volume : Measure (Fin n → E))).restrict
          B_prod) := ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hfin_B⟩
      refine (IntegrableOn.integrable_indicator ?_ hB_meas)
      refine Integrable.mono' (integrable_const (|MΨ| + 1)) hcont_f.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |Ψ (fun j ↦ expEucl H hCl (meE p j))| ≤ MΨ := by
        simpa [Real.norm_eq_abs] using hMΨ _ (Set.mem_univ _)
      have hb_prod : |∏ j : Fin (n + 1), jacEucl H hCl (meE p j)| ≤ 1 := by
        rw [Finset.abs_prod]
        calc (∏ j : Fin (n + 1), |jacEucl H hCl (meE p j)|)
            ≤ ∏ _j : Fin (n + 1), (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                have hsq := haarExpJacobian_sq_le_one (chartToLie H hCl (meE p j))
                have habs : |jacEucl H hCl (meE p j)| ^ 2 ≤ 1 := by rw [sq_abs]; exact hsq
                by_contra hgt; push Not at hgt
                have hgt2 := pow_lt_pow_left₀ hgt (by norm_num) two_ne_zero
                linarith
          _ = 1 := Finset.prod_const_one
      exact (mul_le_of_le_one_right (abs_nonneg _) hb_prod).trans
        (hb1.trans (by linarith [le_abs_self MΨ]))
    rw [MeasureTheory.integral_prod _ hint_E_prod,
      ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ Metric.ball (0 : E) r
    · rw [Set.indicator_of_mem hx, ← integral_indicator hmeas_SEn]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      by_cases hξ : ξ ∈ S_En
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem ((hmeE_mem x ξ).mpr ⟨hx, hξ⟩)]
        have heq_fn : (fun j : Fin (n + 1) ↦ expEucl H hCl (meE (x, ξ) j)) =
            meH (expEucl H hCl x, fun k ↦ expEucl H hCl (ξ k)) := by
          funext j
          exact Fin.cases rfl (fun _ ↦ rfl) j
        have hprod_j : (∏ j : Fin (n + 1), jacEucl H hCl (meE (x, ξ) j)) =
            jacEucl H hCl x * ∏ k : Fin n, jacEucl H hCl (ξ k) := by
          rw [Fin.prod_univ_succ]
          rfl
        rw [heq_fn, hprod_j, mul_assoc]
      · rw [Set.indicator_of_notMem hξ,
          Set.indicator_of_notMem (fun h ↦ hξ ((hmeE_mem x ξ).mp h).2)]
    · rw [Set.indicator_of_notMem hx]
      have hz : (fun ξ : Fin n → E ↦ S_E1.indicator
          (fun η : Fin (n + 1) → E ↦
            Ψ (fun j ↦ expEucl H hCl (η j)) * ∏ j : Fin (n + 1), jacEucl H hCl (η j))
          (meE (x, ξ))) = fun _ ↦ 0 := funext fun ξ ↦
        Set.indicator_of_notMem (fun h ↦ hx ((hmeE_mem x ξ).mp h).1) _
      rw [hz, integral_zero]

/-- **`FCSI2b` (`faithfulNonTreeSaddlePullback`):**
    Joint `49 |Nc|`-bond saddle pullback on `nonTreeHaar4D G Nc Nf` around **any** background
    `W_sad : NonTreeLink4D Nc Nf → G` and radius `0 < r ≤ haarChartRadius H hCl` on arbitrary
    `F : FaithfulGaugeCarrier G d` (zero `IsSubspaceIrreducible`, covering `Spin(4k)`). -/
theorem faithfulNonTreeSaddlePullback
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W_sad : NonTreeLink4D Nc Nf → G)
    {Φ : (NonTreeLink4D Nc Nf → G) → ℝ} (hΦ : Continuous Φ)
    {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F)) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
    (∫ W in { W : NonTreeLink4D Nc Nf → G |
        ∀ w : NonTreeLink4D Nc Nf,
          faithfulOnto F ((W_sad w)⁻¹ * W w) ∈ expBall H hCl r },
      Φ W ∂(nonTreeHaar4D G Nc Nf)) =
    (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      ∫ ξ in { ξ : (Site4D Nc × CellNonTreeIdx) → E |
          ∀ i : Site4D Nc × CellNonTreeIdx, ‖ξ i‖ < r },
        Φ (fun w ↦ W_sad w *
          (faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
          (∏ i : Site4D Nc × CellNonTreeIdx, jacEucl H hCl (ξ i)) ∂volume := by
  intro H hCl E
  let I := Site4D Nc × CellNonTreeIdx
  let n := Fintype.card I
  let eqFin : I ≃ Fin n := Fintype.equivFin I
  let eqLink : Fin n ≃ NonTreeLink4D Nc Nf := eqFin.symm.trans (nonTreeCellEquiv hNf)
  have hcard_eq : Fintype.card (NonTreeLink4D Nc Nf) = n :=
    (Fintype.card_congr eqLink.symm).trans (Fintype.card_fin n)
  -- Map `NonTreeLink4D Nc Nf → G` to `Fin n → H` via left translation by `(W_sad w)⁻¹`.
  let φ_homeo : NonTreeLink4D Nc Nf → G ≃ₜ H := fun w ↦
    (Homeomorph.mulLeft (W_sad w)⁻¹).trans (faithfulHomeomorph F)
  have hmp_coord : ∀ w : NonTreeLink4D Nc Nf,
      MeasurePreserving (φ_homeo w).toMeasurableEquiv (probHaar G) (probHaar H) := fun w ↦ by
    have h1 : MeasurePreserving (MeasurableEquiv.mulLeft (W_sad w)⁻¹) (probHaar G) (probHaar G) :=
      MeasureTheory.measurePreserving_mul_left (probHaar G) (W_sad w)⁻¹
    have h2 : MeasurePreserving (faithfulHomeomorph F).toMeasurableEquiv
        (probHaar G) (probHaar H) :=
      ⟨(faithfulHomeomorph F).continuous.measurable,
        (faithfulRange_haar_and_swapDefect_eq F).1⟩
    exact h2.comp h1
  let h_coord : (NonTreeLink4D Nc Nf → G) ≃ₜ (NonTreeLink4D Nc Nf → H) :=
    { toFun := fun W w ↦ φ_homeo w (W w)
      invFun := fun u w ↦ (φ_homeo w).symm (u w)
      left_inv := fun W ↦ funext fun w ↦ (φ_homeo w).symm_apply_apply (W w)
      right_inv := fun u ↦ funext fun w ↦ (φ_homeo w).apply_symm_apply (u w)
      continuous_toFun := continuous_pi fun w ↦ (φ_homeo w).continuous.comp (continuous_apply w)
      continuous_invFun := continuous_pi fun w ↦
        (φ_homeo w).symm.continuous.comp (continuous_apply w) }
  have hmp_hcoord : MeasurePreserving h_coord.toMeasurableEquiv
      (nonTreeHaar4D G Nc Nf) (Measure.pi fun _ : NonTreeLink4D Nc Nf ↦ probHaar H) := by
    change MeasurePreserving (fun a i ↦ (φ_homeo i).toMeasurableEquiv (a i))
      (Measure.pi fun _ : NonTreeLink4D Nc Nf ↦ probHaar G)
      (Measure.pi fun _ : NonTreeLink4D Nc Nf ↦ probHaar H)
    exact MeasureTheory.measurePreserving_pi (fun _ ↦ probHaar G) (fun _ ↦ probHaar H) hmp_coord
  let h_reidxH := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ H) eqLink.symm
  have hmp_reidxH : MeasurePreserving h_reidxH
      (Measure.pi fun _ : NonTreeLink4D Nc Nf ↦ probHaar H)
      (Measure.pi fun _ : Fin n ↦ probHaar H) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ probHaar H) eqLink.symm
  let me_GH : (NonTreeLink4D Nc Nf → G) ≃ᵐ (Fin n → H) :=
    h_coord.toMeasurableEquiv.trans h_reidxH
  have hmp_GH : MeasurePreserving me_GH
      (nonTreeHaar4D G Nc Nf) (Measure.pi fun _ : Fin n ↦ probHaar H) :=
    hmp_reidxH.comp hmp_hcoord
  have hsymm_GH_cont : Continuous me_GH.symm := by
    refine h_coord.symm.continuous.comp (continuous_pi fun w ↦ ?_)
    change Continuous fun u : Fin n → H ↦ u (eqLink.symm w)
    exact continuous_apply (eqLink.symm w)
  let S_G : Set (NonTreeLink4D Nc Nf → G) :=
    { W | ∀ w, faithfulOnto F ((W_sad w)⁻¹ * W w) ∈ expBall H hCl r }
  let S_FinH : Set (Fin n → H) := { u | ∀ k : Fin n, u k ∈ expBall H hCl r }
  have hmeas_exp : MeasurableSet (expBall H hCl r) := measurableSet_expBall H hCl hr
  have hmeas_SG : MeasurableSet S_G := by
    have heq : S_G = Set.univ.pi
        (fun w : NonTreeLink4D Nc Nf ↦
          (fun g : G ↦ faithfulOnto F ((W_sad w)⁻¹ * g)) ⁻¹' expBall H hCl r) := by
      ext W; simp only [S_G, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_preimage]
    rw [heq]
    exact MeasurableSet.univ_pi fun w ↦ hmeas_exp.preimage
      ((continuous_faithfulOnto F).comp (continuous_const.mul continuous_id)).measurable
  have hmeas_SFinH : MeasurableSet S_FinH := by
    have heq : S_FinH = Set.univ.pi (fun _ : Fin n ↦ expBall H hCl r) := by
      ext u; simp only [S_FinH, Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ hmeas_exp
  -- Pull `S_G` to `S_FinH` along `me_GH.symm`.
  conv_lhs =>
    rw [← integral_indicator hmeas_SG, ← hmp_GH.symm.map_eq,
      me_GH.symm.measurableEmbedding.integral_map]
  have hind_GH : (fun u : Fin n → H ↦ S_G.indicator Φ (me_GH.symm u)) =
      S_FinH.indicator (fun u : Fin n → H ↦ Φ (me_GH.symm u)) := by
    funext u
    have hiff : me_GH.symm u ∈ S_G ↔ u ∈ S_FinH := by
      constructor
      · intro hW k
        have hw := hW (eqLink k)
        have happly : faithfulOnto F ((W_sad (eqLink k))⁻¹ * me_GH.symm u (eqLink k)) = u k := by
          change φ_homeo (eqLink k) (h_coord.symm (h_reidxH.symm u) (eqLink k)) = u k
          have h1 : h_coord.symm (h_reidxH.symm u) (eqLink k) =
              (φ_homeo (eqLink k)).symm (h_reidxH.symm u (eqLink k)) := rfl
          rw [h1, (φ_homeo (eqLink k)).apply_symm_apply]
          simp [h_reidxH, MeasurableEquiv.piCongrLeft]
        rwa [happly] at hw
      · intro hu w
        have hk := hu (eqLink.symm w)
        have happly : faithfulOnto F ((W_sad w)⁻¹ * me_GH.symm u w) = u (eqLink.symm w) := by
          change φ_homeo w (h_coord.symm (h_reidxH.symm u) w) = u (eqLink.symm w)
          have h1 : h_coord.symm (h_reidxH.symm u) w =
              (φ_homeo w).symm (h_reidxH.symm u w) := rfl
          rw [h1, (φ_homeo w).apply_symm_apply]
          simp [h_reidxH, MeasurableEquiv.piCongrLeft]
        rwa [happly]
    by_cases hu : u ∈ S_FinH
    · rw [Set.indicator_of_mem (hiff.mpr hu), Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem (fun h ↦ hu (hiff.mp h)), Set.indicator_of_notMem hu]
  rw [hind_GH, integral_indicator hmeas_SFinH,
    fin_pi_expBall_eq_integral_jacobian_fcsi H hCl hr0 hr n
      (show Continuous fun u : Fin n → H ↦ Φ (me_GH.symm u) from hΦ.comp hsymm_GH_cont),
    hcard_eq]
  congr 1
  -- Reindex `Fin n → E` back to `I → E` via `eqFin`.
  let me_IE := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ E) eqFin
  have hmp_IE : MeasurePreserving me_IE (volume : Measure (I → E))
      (volume : Measure (Fin n → E)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ (volume : Measure E)) eqFin
  let S_FinE : Set (Fin n → E) := { η | ∀ k : Fin n, ‖η k‖ < r }
  let S_IE : Set (I → E) := { ξ | ∀ i : I, ‖ξ i‖ < r }
  have hmeas_SFinE : MeasurableSet S_FinE := by
    have heq : S_FinE = Set.univ.pi (fun _ : Fin n ↦ Metric.ball (0 : E) r) := by
      ext η; simp only [S_FinE, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball,
        dist_zero_right]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  have hmeas_SIE : MeasurableSet S_IE := by
    have heq : S_IE = Set.univ.pi (fun _ : I ↦ Metric.ball (0 : E) r) := by
      ext ξ; simp only [S_IE, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball,
        dist_zero_right]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  rw [← integral_indicator hmeas_SFinE, ← hmp_IE.map_eq,
    me_IE.measurableEmbedding.integral_map, ← integral_indicator hmeas_SIE]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Function.comp_apply]
  have hiff_E : me_IE ξ ∈ S_FinE ↔ ξ ∈ S_IE := by
    constructor
    · intro h i
      have hk := h (eqFin i)
      simpa [me_IE, MeasurableEquiv.piCongrLeft] using hk
    · intro h k
      obtain ⟨i, rfl⟩ := eqFin.surjective k
      simpa [me_IE, MeasurableEquiv.piCongrLeft] using h i
  by_cases hξ : ξ ∈ S_IE
  · rw [Set.indicator_of_mem (hiff_E.mpr hξ), Set.indicator_of_mem hξ]
    have hprod_eq : (∏ k : Fin n, jacEucl H hCl (me_IE ξ k)) =
        ∏ i : I, jacEucl H hCl (ξ i) := by
      rw [← Equiv.prod_comp eqFin]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [me_IE, MeasurableEquiv.piCongrLeft]
    have harg_eq : me_GH.symm (fun k : Fin n ↦ expEucl H hCl (me_IE ξ k)) =
        fun w ↦ W_sad w *
          (faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w))) := by
      funext w
      change (φ_homeo w).symm (h_reidxH.symm (fun k ↦ expEucl H hCl (me_IE ξ k)) w) = _
      have hr_w : h_reidxH.symm (fun k ↦ expEucl H hCl (me_IE ξ k)) w =
          expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)) := by
        simp [h_reidxH, me_IE, eqLink, MeasurableEquiv.piCongrLeft]
      rw [hr_w]
      change (Homeomorph.mulLeft (W_sad w)⁻¹).symm
        ((faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) = _
      apply (Homeomorph.mulLeft (W_sad w)⁻¹).injective
      simp
    rw [harg_eq, hprod_eq]
  · rw [Set.indicator_of_notMem (fun h ↦ hξ (hiff_E.mp h)), Set.indicator_of_notMem hξ]

/-- **`FCSI2c` (`faithfulHaarChartConst_doubled_sq_eq`):**
    Exact cancellation of `haarChartConst H hCl` in the `2 log Z(boxHalf4D) - log Z(boxFull4D)`
    doubled-cover ratio across all `49 |Nc|` non-tree links. -/
theorem faithfulHaarChartConst_doubled_sq_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (L_c : ℕ) [NeZero L_c] :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    0 < haarChartConst H hCl ∧
      ((haarChartConst H hCl) ^
        (Fintype.card (NonTreeLink4D (boxHalf4D L_c) (dyadicGrid (boxHalf4D L_c) 1)))) ^ 2 =
      (haarChartConst H hCl) ^
        (Fintype.card (NonTreeLink4D (boxFull4D L_c) (dyadicGrid (boxFull4D L_c) 1))) := by
  intro H hCl
  refine ⟨haarChartConst_pos H hCl, ?_⟩
  have hc_h : Fintype.card (NonTreeLink4D (boxHalf4D L_c) (dyadicGrid (boxHalf4D L_c) 1)) =
      Fintype.card (Site4D (boxHalf4D L_c) × CellNonTreeIdx) :=
    (Fintype.card_congr (nonTreeCellEquiv (fun _ ↦ rfl))).symm
  have hc_f : Fintype.card (NonTreeLink4D (boxFull4D L_c) (dyadicGrid (boxFull4D L_c) 1)) =
      Fintype.card (Site4D (boxFull4D L_c) × CellNonTreeIdx) :=
    (Fintype.card_congr (nonTreeCellEquiv (fun _ ↦ rfl))).symm
  have h2 : Fintype.card (Site4D (boxFull4D L_c) × CellNonTreeIdx) =
      Fintype.card (Site4D (boxHalf4D L_c) × CellNonTreeIdx) * 2 := by
    rw [← Fintype.card_congr (sheetCellEquiv_fcsi L_c), Fintype.card_prod, Fintype.card_bool,
      mul_comm]
  rw [hc_h, hc_f, h2, pow_mul]

/-- **`FCSI2d` (`stapledLinkKer_reciprocal_probHaar_eq`):**
    Exact `probHaar G` integral representation of the reciprocal normalization of `stapledLinkKer`:
    `(stapledLinkKer G s a U ℓ v₀)⁻¹ = ∫ w, (stapledLinkKer ... (v₀ * w) / stapledLinkKer ... v₀)
    ∂(probHaar G)` for every base point `v₀ : G`. -/
theorem stapledLinkKer_reciprocal_probHaar_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v₀ : G) :
    0 < stapledLinkKer G s a U ℓ v₀ ∧
      (stapledLinkKer G s a U ℓ v₀)⁻¹ =
        ∫ w : G, (stapledLinkKer G s a U ℓ (v₀ * w) / stapledLinkKer G s a U ℓ v₀)
          ∂(probHaar G) := by
  have hnorm_pos : 0 < stapledLinkNorm G s a U ℓ := stapledLinkNorm_pos G hs a U ℓ
  have hker_pos : 0 < stapledLinkKer G s a U ℓ v₀ :=
    div_pos (Real.exp_pos _) hnorm_pos
  refine ⟨hker_pos, ?_⟩
  have hratio : ∀ w : G,
      stapledLinkKer G s a U ℓ (v₀ * w) / stapledLinkKer G s a U ℓ v₀ =
        Real.exp (stapledLinkAct s a U ℓ (v₀ * w)) / Real.exp (stapledLinkAct s a U ℓ v₀) :=
    fun w ↦ by unfold stapledLinkKer; exact div_div_div_cancel_right₀ hnorm_pos.ne' _ _
  simp_rw [hratio]
  rw [MeasureTheory.integral_div]
  have hleft : (∫ w : G, Real.exp (stapledLinkAct s a U ℓ (v₀ * w)) ∂(probHaar G)) =
      stapledLinkNorm G s a U ℓ :=
    MeasureTheory.integral_mul_left_eq_self (fun u : G ↦ Real.exp (stapledLinkAct s a U ℓ u)) v₀
  rw [hleft]
  unfold stapledLinkKer
  exact inv_div _ _

private lemma single_exp_lin_fcsi {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8) (hA : frobNorm A ≤ M₀) :
    frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * M₀ ^ 2 ∧
      frobNorm (NormedSpace.exp A - 1) ≤ 2 * M₀ := by
  have hle1 : frobNorm A ≤ 1 := hA.trans (by linarith)
  have hexp4 : Real.exp (frobNorm A) ≤ 4 :=
    (Real.exp_le_exp.mpr hle1).trans (by linarith [Real.exp_one_lt_d9])
  have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 2) A
  rw [expTaylorPoly_two] at hrem
  have hf2 : ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num [Nat.factorial]
  rw [hf2] at hrem
  have hsub : NormedSpace.exp A - (1 + A) = NormedSpace.exp A - 1 - A := by abel
  rw [hsub] at hrem
  have hp2 : frobNorm A ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg A) hA 2
  have herr : frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * M₀ ^ 2 := by
    calc frobNorm (NormedSpace.exp A - 1 - A)
        ≤ (1 / 2 : ℝ) * frobNorm A ^ 2 * Real.exp (frobNorm A) := hrem
      _ ≤ (1 / 2 : ℝ) * M₀ ^ 2 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by norm_num)) hexp4
            (Real.exp_pos _).le (by positivity)
      _ = 2 * M₀ ^ 2 := by ring
  refine ⟨herr, ?_⟩
  have h1 : NormedSpace.exp A - 1 = (NormedSpace.exp A - 1 - A) + A := by abel
  rw [h1]
  have htri := frobNorm_add_le (NormedSpace.exp A - 1 - A) A
  nlinarith

private lemma half_frobNorm_sq_sub_le_fcsi {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |(1 / 2 : ℝ) * frobNorm A ^ 2 - (1 / 2 : ℝ) * frobNorm B ^ 2| ≤
      frobNorm B * frobNorm (A - B) + (1 / 2 : ℝ) * frobNorm (A - B) ^ 2 := by
  have habs_fn : |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
    have h1 : frobNorm A ≤ frobNorm (A - B) + frobNorm B := by
      simpa [sub_add_cancel] using frobNorm_add_le (A - B) B
    have h2 : frobNorm B ≤ frobNorm (A - B) + frobNorm A := by
      have h := frobNorm_add_le (B - A) A
      simpa [sub_add_cancel, frobNorm_sub_rev] using h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : frobNorm A ≤ frobNorm B + frobNorm (A - B) := by
    have h := frobNorm_add_le B (A - B)
    simpa [add_sub_cancel] using h
  have hrew : (1 / 2 : ℝ) * frobNorm A ^ 2 - (1 / 2 : ℝ) * frobNorm B ^ 2 =
      (1 / 2 : ℝ) * ((frobNorm A - frobNorm B) * (frobNorm A + frobNorm B)) := by ring
  rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))]
  have hm := mul_le_mul habs_fn
    (by linarith : frobNorm A + frobNorm B ≤ 2 * frobNorm B + frobNorm (A - B))
    (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))
    (frobNorm_nonneg (A - B))
  have hexp : frobNorm (A - B) * (2 * frobNorm B + frobNorm (A - B)) =
      2 * (frobNorm B * frobNorm (A - B)) + frobNorm (A - B) ^ 2 := by ring
  rw [hexp] at hm
  linarith

private lemma unitary_mul_lin_fcsi {d : ℕ}
    (u₁ u₂ : Matrix.unitaryGroup (Fin d) ℂ)
    (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ)
    {E₁ E₂ R₁ R₂ D₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (he₁ : frobNorm (u₁.1 - 1 - A₁) ≤ E₁)
    (he₂ : frobNorm (u₂.1 - 1 - A₂) ≤ E₂)
    (hr₁ : frobNorm (u₁.1 - 1) ≤ R₁)
    (hd₂ : frobNorm (u₂.1 - 1) ≤ D₂)
    (ha₂ : frobNorm A₂ ≤ R₂) :
    frobNorm ((u₁ * u₂).1 - 1 - (A₁ + A₂)) ≤ E₁ + E₂ + R₁ * R₂ ∧
      frobNorm ((u₁ * u₂).1 - 1) ≤ R₁ + D₂ := by
  have hid1 : (u₁ * u₂).1 - 1 - (A₁ + A₂) =
      (u₁.1 - 1 - A₁) + u₁.1 * (u₂.1 - 1 - A₂) + (u₁.1 - 1) * A₂ := by
    change u₁.1 * u₂.1 - 1 - (A₁ + A₂) = _; noncomm_ring
  have hid2 : (u₁ * u₂).1 - 1 = (u₁.1 - 1) + u₁.1 * (u₂.1 - 1) := by
    change u₁.1 * u₂.1 - 1 = _; noncomm_ring
  have hu_iso1 : frobNorm (u₁.1 * (u₂.1 - 1 - A₂)) = frobNorm (u₂.1 - 1 - A₂) :=
    frobNorm_unitary_mul_left u₁ (u₂.1 - 1 - A₂)
  have hu_iso2 : frobNorm (u₁.1 * (u₂.1 - 1)) = frobNorm (u₂.1 - 1) :=
    frobNorm_unitary_mul_left u₁ (u₂.1 - 1)
  have hmul_le : frobNorm ((u₁.1 - 1) * A₂) ≤ R₁ * R₂ :=
    (frobNorm_mul_le _ _).trans (mul_le_mul hr₁ ha₂ (frobNorm_nonneg _) hR₁)
  refine ⟨?_, ?_⟩
  · rw [hid1]
    have ht1 := frobNorm_add_le
      ((u₁.1 - 1 - A₁) + u₁.1 * (u₂.1 - 1 - A₂)) ((u₁.1 - 1) * A₂)
    have ht2 := frobNorm_add_le (u₁.1 - 1 - A₁) (u₁.1 * (u₂.1 - 1 - A₂))
    rw [hu_iso1] at ht2
    linarith
  · rw [hid2]
    have ht := frobNorm_add_le (u₁.1 - 1) (u₁.1 * (u₂.1 - 1))
    rw [hu_iso2] at ht
    linarith

private lemma unitary_inv_lin_fcsi {d : ℕ}
    (u : Matrix.unitaryGroup (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ)
    {E R A_b : ℝ} (hAb : 0 ≤ A_b)
    (he : frobNorm (u.1 - 1 - B) ≤ E)
    (hr : frobNorm (u.1 - 1) ≤ R)
    (hb : frobNorm B ≤ A_b) :
    frobNorm ((u⁻¹).1 - 1 - (-B)) ≤ E + A_b * R ∧
      frobNorm ((u⁻¹).1 - 1) ≤ R := by
  have hinv : (u⁻¹).1 * u.1 = 1 := by
    change (u⁻¹ * u).1 = 1; rw [inv_mul_cancel]; rfl
  have hmul_u : ((u⁻¹).1 - 1 - (-B)) * u.1 = -(u.1 - 1 - B) + B * (u.1 - 1) := by
    calc ((u⁻¹).1 - 1 - (-B)) * u.1
        = (u⁻¹).1 * u.1 - u.1 + B * u.1 := by noncomm_ring
      _ = 1 - u.1 + B * u.1 := by rw [hinv]
      _ = -(u.1 - 1 - B) + B * (u.1 - 1) := by noncomm_ring
  have hiso1 : frobNorm ((u⁻¹).1 - 1 - (-B)) = frobNorm (((u⁻¹).1 - 1 - (-B)) * u.1) :=
    (frobNorm_unitary_mul_right _ u).symm
  have hmul_dev : ((u⁻¹).1 - 1) * u.1 = -(u.1 - 1) := by
    calc ((u⁻¹).1 - 1) * u.1 = (u⁻¹).1 * u.1 - u.1 := by noncomm_ring
      _ = 1 - u.1 := by rw [hinv]
      _ = -(u.1 - 1) := by abel
  have hiso2 : frobNorm ((u⁻¹).1 - 1) = frobNorm (((u⁻¹).1 - 1) * u.1) :=
    (frobNorm_unitary_mul_right _ u).symm
  refine ⟨?_, ?_⟩
  · rw [hiso1, hmul_u]
    have ht := frobNorm_add_le (-(u.1 - 1 - B)) (B * (u.1 - 1))
    rw [frobNorm_neg] at ht
    have hm : frobNorm (B * (u.1 - 1)) ≤ A_b * R :=
      (frobNorm_mul_le _ _).trans (mul_le_mul hb hr (frobNorm_nonneg _) hAb)
    linarith
  · rw [hiso2, hmul_dev, frobNorm_neg]; exact hr

private lemma stapledPath_lin_fcsi
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (Z : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (heU : ∀ e, frobNorm (F.rep.ρ (U e) - 1 - Z e) ≤ 2 * M₀ ^ 2)
    (hrU : ∀ e, frobNorm (F.rep.ρ (U e) - 1) ≤ 2 * M₀)
    (hZ : ∀ e, frobNorm (Z e) ≤ M₀)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    frobNorm (F.rep.ρ (stapledPathHolonomy U ℓ η σ) - 1 - linStapledPath Z ℓ η σ) ≤
        142 * M₀ ^ 2 ∧
      frobNorm (linStapledPath Z ℓ η σ) ≤ 10 * M₀ := by
  have hcond : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      frobNorm ((repToUnitaryHom F.rep (condStepHol U y ν b)).1 - 1 - linCondStep Z y ν b) ≤
        2 * M₀ ^ 2 ∧
      frobNorm ((repToUnitaryHom F.rep (condStepHol U y ν b)).1 - 1) ≤ 2 * M₀ ∧
      frobNorm (linCondStep Z y ν b) ≤ M₀ := fun y ν b ↦ by
    cases b
    · simp only [condStepHol, linCondStep, Bool.cond_false, map_one, sub_zero]
      have hz : ((1 : Matrix.unitaryGroup (Fin d) ℂ).1 - 1) = 0 := sub_self 1
      rw [hz, frobNorm_zero]
      exact ⟨by positivity, by positivity, hM₀⟩
    · exact ⟨heU (y, ν), hrU (y, ν), hZ (y, ν)⟩
  have hfwd : ∀ (y0 : Site4D Nf),
      let uF := repToUnitaryHom F.rep (fwdTransPath U y0 η σ)
      frobNorm (uF.1 - 1 - linFwdTrans Z y0 η σ) ≤ 20 * M₀ ^ 2 ∧
        frobNorm (uF.1 - 1) ≤ 8 * M₀ ∧
        frobNorm (linFwdTrans Z y0 η σ) ≤ 4 * M₀ := fun y0 ↦ by
    let y1 := condStepSite y0 (σ 0) (η (σ 0))
    let y2 := condStepSite y1 (σ 1) (η (σ 1))
    let y3 := condStepSite y2 (σ 2) (η (σ 2))
    obtain ⟨he0, hr0, ha0⟩ := hcond y0 (σ 0) (η (σ 0))
    obtain ⟨he1, hr1, ha1⟩ := hcond y1 (σ 1) (η (σ 1))
    obtain ⟨he2, hr2, ha2⟩ := hcond y2 (σ 2) (η (σ 2))
    obtain ⟨he3, hr3, ha3⟩ := hcond y3 (σ 3) (η (σ 3))
    obtain ⟨he01, hr01⟩ := unitary_mul_lin_fcsi
      (repToUnitaryHom F.rep (condStepHol U y0 (σ 0) (η (σ 0))))
      (repToUnitaryHom F.rep (condStepHol U y1 (σ 1) (η (σ 1))))
      _ _ (by positivity : 0 ≤ 2 * M₀) he0 he1 hr0 hr1 ha1
    obtain ⟨he012, hr012⟩ := unitary_mul_lin_fcsi _ _ _ _
      (by positivity : 0 ≤ 2 * M₀ + 2 * M₀) he01 he2 hr01 hr2 ha2
    obtain ⟨he0123, hr0123⟩ := unitary_mul_lin_fcsi _ _ _ _
      (by positivity : 0 ≤ (2 * M₀ + 2 * M₀) + 2 * M₀) he012 he3 hr012 hr3 ha3
    have hhom : repToUnitaryHom F.rep (fwdTransPath U y0 η σ) =
        repToUnitaryHom F.rep (condStepHol U y0 (σ 0) (η (σ 0))) *
          repToUnitaryHom F.rep (condStepHol U y1 (σ 1) (η (σ 1))) *
          repToUnitaryHom F.rep (condStepHol U y2 (σ 2) (η (σ 2))) *
          repToUnitaryHom F.rep (condStepHol U y3 (σ 3) (η (σ 3))) := by
      unfold fwdTransPath; dsimp only [y1, y2, y3]; simp only [map_mul]
    have hlin : linFwdTrans Z y0 η σ =
        linCondStep Z y0 (σ 0) (η (σ 0)) + linCondStep Z y1 (σ 1) (η (σ 1)) +
          linCondStep Z y2 (σ 2) (η (σ 2)) + linCondStep Z y3 (σ 3) (η (σ 3)) := rfl
    have ha_sum : frobNorm (linFwdTrans Z y0 η σ) ≤ 4 * M₀ := by
      rw [hlin]
      have t1 := frobNorm_add_le
        (linCondStep Z y0 (σ 0) (η (σ 0)) + linCondStep Z y1 (σ 1) (η (σ 1)) +
          linCondStep Z y2 (σ 2) (η (σ 2)))
        (linCondStep Z y3 (σ 3) (η (σ 3)))
      have t2 := frobNorm_add_le
        (linCondStep Z y0 (σ 0) (η (σ 0)) + linCondStep Z y1 (σ 1) (η (σ 1)))
        (linCondStep Z y2 (σ 2) (η (σ 2)))
      have t3 := frobNorm_add_le (linCondStep Z y0 (σ 0) (η (σ 0)))
        (linCondStep Z y1 (σ 1) (η (σ 1)))
      linarith
    refine ⟨?_, ?_, ha_sum⟩
    · rw [hhom, hlin]; exact he0123.trans_eq (by ring)
    · rw [hhom]; exact hr0123.trans_eq (by ring)
  let z_w := blockSite4D (Nf := Nf) ℓ.1 η
  obtain ⟨he_f, hr_f, ha_f⟩ := hfwd (dblSite4D ℓ.1)
  obtain ⟨he_b, hr_b, ha_b⟩ := hfwd (dblSite4D (shiftSite4D ℓ.1 ℓ.2))
  obtain ⟨he_long, hr_long⟩ := unitary_mul_lin_fcsi
    (repToUnitaryHom F.rep (U (z_w, ℓ.2)))
    (repToUnitaryHom F.rep (U (shiftSite4D z_w ℓ.2, ℓ.2)))
    (Z (z_w, ℓ.2)) (Z (shiftSite4D z_w ℓ.2, ℓ.2))
    (by positivity : 0 ≤ 2 * M₀) (heU _) (heU _) (hrU _) (hrU _) (hZ _)
  have ha_long : frobNorm (linLongTwoStep Z z_w ℓ.2) ≤ 2 * M₀ := by
    unfold linLongTwoStep
    linarith [frobNorm_add_le (Z (z_w, ℓ.2)) (Z (shiftSite4D z_w ℓ.2, ℓ.2)),
      hZ (z_w, ℓ.2), hZ (shiftSite4D z_w ℓ.2, ℓ.2)]
  have hlong_hom : repToUnitaryHom F.rep (longTwoStep U z_w ℓ.2) =
      repToUnitaryHom F.rep (U (z_w, ℓ.2)) *
        repToUnitaryHom F.rep (U (shiftSite4D z_w ℓ.2, ℓ.2)) := by
    unfold longTwoStep; simp only [map_mul]
  rw [← hlong_hom] at he_long hr_long
  obtain ⟨he_fl, hr_fl⟩ := unitary_mul_lin_fcsi
    (repToUnitaryHom F.rep (fwdTransPath U (dblSite4D ℓ.1) η σ))
    (repToUnitaryHom F.rep (longTwoStep U z_w ℓ.2))
    (linFwdTrans Z (dblSite4D ℓ.1) η σ) (linLongTwoStep Z z_w ℓ.2)
    (by positivity : 0 ≤ 8 * M₀) he_f he_long hr_f hr_long ha_long
  obtain ⟨he_inv, hr_inv⟩ := unitary_inv_lin_fcsi
    (repToUnitaryHom F.rep (fwdTransPath U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ))
    (linFwdTrans Z (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)
    (by positivity : 0 ≤ 4 * M₀) he_b hr_b ha_b
  have ha_neg_b : frobNorm (-linFwdTrans Z (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ) ≤ 4 * M₀ := by
    rw [frobNorm_neg]; exact ha_b
  obtain ⟨he_all, _⟩ := unitary_mul_lin_fcsi _ _ _ _
    (by positivity : 0 ≤ 8 * M₀ + (2 * M₀ + 2 * M₀)) he_fl he_inv hr_fl hr_inv ha_neg_b
  have hhom_sp : repToUnitaryHom F.rep (stapledPathHolonomy U ℓ η σ) =
      (repToUnitaryHom F.rep (fwdTransPath U (dblSite4D ℓ.1) η σ) *
        repToUnitaryHom F.rep (longTwoStep U z_w ℓ.2)) *
        (repToUnitaryHom F.rep (fwdTransPath U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ))⁻¹ := by
    unfold stapledPathHolonomy; dsimp only [z_w]; simp only [map_mul, map_inv]
  have hlin_eq : linFwdTrans Z (dblSite4D ℓ.1) η σ + linLongTwoStep Z z_w ℓ.2 +
      (-linFwdTrans Z (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ) = linStapledPath Z ℓ η σ := by
    unfold linStapledPath; abel
  have ha_tot : frobNorm (linStapledPath Z ℓ η σ) ≤ 10 * M₀ := by
    rw [← hlin_eq]
    have ht1 := frobNorm_add_le
      (linFwdTrans Z (dblSite4D ℓ.1) η σ + linLongTwoStep Z z_w ℓ.2)
      (-linFwdTrans Z (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)
    have ht2 := frobNorm_add_le (linFwdTrans Z (dblSite4D ℓ.1) η σ) (linLongTwoStep Z z_w ℓ.2)
    linarith
  refine ⟨?_, ha_tot⟩
  change frobNorm ((repToUnitaryHom F.rep (stapledPathHolonomy U ℓ η σ)).1 - 1 - _) ≤ _
  rw [hhom_sp, ← hlin_eq]
  exact he_all.trans_eq (by ring)

/-- **`FCSI2e` (`faithful_stapledLinkKer_reciprocal_laplace_bounds`):**
    Quantitative shrinking-`r_w` two-sided Gaussian Laplace bounds on
    `(stapledLinkKer G F.wilsonPlaq a U ℓ v₀)⁻¹` at
    `v₀ = expElemFaithful F (linStapledAvg Z ℓ) ...` (`30 * M_tot ≤ r_w / 4`), with `192`-path
    internal dispersion identically cancelled and exterior tail bounded by
    `Real.exp (-(a / 40) * r_w ^ 2)`. -/
theorem faithful_stapledLinkKer_reciprocal_laplace_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    {a M_tot r_w : ℝ} (ha : 0 < a) (hM_nn : 0 ≤ M_tot) (hrw_pos : 0 < r_w)
    (hrw_chart : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hM_rw : 30 * M_tot ≤ r_w / 4)
    (hext_floor : ∀ g : G,
      faithfulOnto F g ∉ expBall (faithfulRange F) (isClosed_faithfulRange F) r_w →
        (1 / 8 : ℝ) * r_w ^ 2 ≤ (d : ℝ) - F.wilsonPlaq g)
    {U : Link4D Nf → G} {Z : Link4D Nf → F.lieAlg}
    (heU : ∀ e, frobNorm (F.rep.ρ (U e) - 1 - (Z e).1) ≤ 2 * M_tot ^ 2)
    (hrU : ∀ e, frobNorm (F.rep.ρ (U e) - 1) ≤ 2 * M_tot)
    (hZ : ∀ e, frobNorm (Z e).1 ≤ M_tot)
    (ℓ : Link4D Nc) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
    let v₀ : G := expElemFaithful F (linStapledAvg (fun e ↦ (Z e).1) ℓ)
      (linStapledAvg_mem_lieAlg_fcbm F Z ℓ)
    let I_gauss : ℝ := ∫ ξ in Metric.ball (0 : E) r_w, Real.exp (-(a / 2) * ‖ξ‖ ^ 2) ∂volume
    haarChartConst H hCl * (1 / 2 : ℝ) ^ (lieDimSubgroup H hCl) *
        Real.exp (-20 * a * r_w ^ 3) * I_gauss ≤
      (stapledLinkKer G F.wilsonPlaq a U ℓ v₀)⁻¹ ∧
    (stapledLinkKer G F.wilsonPlaq a U ℓ v₀)⁻¹ ≤
      haarChartConst H hCl * Real.exp (20 * a * r_w ^ 3) * I_gauss +
        Real.exp (-(a / 40) * r_w ^ 2) := by
  intro H hCl E v₀ I_gauss
  have hrw_10 : r_w ≤ 1 / 10 := hrw_chart.trans (haarChartRadius_le_tenth H hCl)
  have hM_120 : M_tot ≤ r_w / 120 := by linarith
  have hM_1200 : M_tot ≤ 1 / 1200 := by linarith
  have hM2_M : 1000 * M_tot ^ 2 ≤ M_tot := by
    have h1 := mul_le_mul_of_nonneg_left hM_1200 hM_nn
    have h2 : M_tot * M_tot = M_tot ^ 2 := by ring
    linarith
  have hM2_rw2 : 10000 * M_tot ^ 2 ≤ r_w ^ 2 := by
    have h1 : 100 * M_tot ≤ r_w := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (100 * M_tot) ^ 2 = 10000 * M_tot ^ 2 := by ring
    linarith
  have hMrw_rw2 : 100 * (M_tot * r_w) ≤ r_w ^ 2 := by
    have h1 : 100 * M_tot ≤ r_w := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hrw_pos.le
    have h3 : (100 * M_tot) * r_w = 100 * (M_tot * r_w) := by ring
    have h4 : r_w * r_w = r_w ^ 2 := by ring
    linarith
  set Y₀ := linStapledAvg (fun e ↦ (Z e).1) ℓ
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hY₀_bd : frobNorm Y₀ ≤ 10 * M_tot := by
    dsimp [Y₀]; unfold linStapledAvg
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
    calc (1 / 192 : ℝ) * frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            linStapledPath (fun e ↦ (Z e).1) ℓ η σ)
        ≤ (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm (linStapledPath (fun e ↦ (Z e).1) ℓ η σ) :=
          mul_le_mul_of_nonneg_left
            ((frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ frobNorm_sum_le _ _))
            (by norm_num)
      _ ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (10 * M_tot) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦
              (stapledPath_lin_fcsi F U (fun e ↦ (Z e).1) hM_nn heU hrU hZ ℓ η σ).2)
            (by norm_num)
      _ = 10 * M_tot := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          ring
  obtain ⟨hev₀, hrv₀⟩ := single_exp_lin_fcsi (by positivity : 0 ≤ 10 * M_tot) (by linarith) hY₀_bd
  have hv₀_val : F.rep.ρ v₀ = NormedSpace.exp Y₀ := rep_expElemFaithful F _ _
  rw [← hv₀_val] at hev₀ hrv₀
  -- Tight `11 * M_tot` bounds on `F.rep.ρ v₀ - 1` and `F.rep.ρ (stapledPathHolonomy U ℓ η σ) - 1`.
  have hv₀_11 : frobNorm (F.rep.ρ v₀ - 1) ≤ 11 * M_tot := by
    have hsplit : F.rep.ρ v₀ - 1 = (F.rep.ρ v₀ - 1 - Y₀) + Y₀ := by abel
    rw [hsplit]
    have ht := frobNorm_add_le (F.rep.ρ v₀ - 1 - Y₀) Y₀
    have hr : 2 * (10 * M_tot) ^ 2 = 200 * M_tot ^ 2 := by ring
    linarith [sq_nonneg M_tot]
  have hS_11 : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      frobNorm (F.rep.ρ (stapledPathHolonomy U ℓ η σ) - 1) ≤ 11 * M_tot := fun η σ ↦ by
    obtain ⟨heS, haS⟩ := stapledPath_lin_fcsi F U (fun e ↦ (Z e).1) hM_nn heU hrU hZ ℓ η σ
    have hsplit : F.rep.ρ (stapledPathHolonomy U ℓ η σ) - 1 =
        (F.rep.ρ (stapledPathHolonomy U ℓ η σ) - 1 - linStapledPath (fun e ↦ (Z e).1) ℓ η σ) +
          linStapledPath (fun e ↦ (Z e).1) ℓ η σ := by abel
    rw [hsplit]
    have ht := frobNorm_add_le
      (F.rep.ρ (stapledPathHolonomy U ℓ η σ) - 1 - linStapledPath (fun e ↦ (Z e).1) ℓ η σ)
      (linStapledPath (fun e ↦ (Z e).1) ℓ η σ)
    linarith [sq_nonneg M_tot]
  -- Transfer integral over `probHaar G` to `probHaar H` and split on `expBall H hCl r_w`.
  let R_G : G → ℝ := fun w ↦
    stapledLinkKer G F.wilsonPlaq a U ℓ (v₀ * w) / stapledLinkKer G F.wilsonPlaq a U ℓ v₀
  let R_H : H → ℝ := fun u ↦ R_G ((faithfulHomeomorph F).symm u)
  have hnorm_pos : 0 < stapledLinkNorm G F.wilsonPlaq a U ℓ :=
    stapledLinkNorm_pos G F.continuous_wilsonPlaq a U ℓ
  have hRG_eq_exp : ∀ w : G,
      R_G w = Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ (v₀ * w) -
        stapledLinkAct F.wilsonPlaq a U ℓ v₀) := fun w ↦ by
    dsimp [R_G]; unfold stapledLinkKer
    rw [div_div_div_cancel_right₀ hnorm_pos.ne', ← Real.exp_sub]
  have hRG_cont : Continuous R_G := by
    rw [show R_G = fun w ↦ Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ (v₀ * w) -
      stapledLinkAct F.wilsonPlaq a U ℓ v₀) from funext hRG_eq_exp]
    have hc : Continuous (fun w : G ↦ stapledLinkAct F.wilsonPlaq a U ℓ (v₀ * w)) := by
      have heq : (fun w : G ↦ stapledLinkAct F.wilsonPlaq a U ℓ (v₀ * w)) =
          fun w ↦ (a / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * (v₀ * w)) :=
        funext fun _ ↦ by rw [stapledLinkAct_def]
      rw [heq]
      exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        continuous_finsetSum _ fun _ _ ↦
          F.continuous_wilsonPlaq.comp (continuous_const.mul (continuous_const.mul continuous_id)))
    exact Real.continuous_exp.comp (hc.sub continuous_const)
  have hRH_cont : Continuous R_H := hRG_cont.comp (faithfulHomeomorph F).symm.continuous
  have hRH_pos : ∀ u : H, 0 < R_H u := fun u ↦ by dsimp [R_H]; rw [hRG_eq_exp]; exact Real.exp_pos _
  obtain ⟨_, hrec_eq⟩ := stapledLinkKer_reciprocal_probHaar_eq G F.continuous_wilsonPlaq a U ℓ v₀
  have hrec_H : (stapledLinkKer G F.wilsonPlaq a U ℓ v₀)⁻¹ =
      ∫ u : H, R_H u ∂(probHaar H) := by
    rw [hrec_eq, ← (faithfulRange_haar_and_swapDefect_eq F).1]
    have hmap := MeasureTheory.integral_map (continuous_faithfulOnto F).measurable.aemeasurable
      (by rw [(faithfulRange_haar_and_swapDefect_eq F).1]; exact hRH_cont.aestronglyMeasurable)
    rw [hmap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp [R_H]
    have hsym : (faithfulHomeomorph F).symm (faithfulOnto F w) = w :=
      (MulEquiv.ofBijective (faithfulOnto F) (bijective_faithfulOnto F)).symm_apply_apply w
    rw [hsym]
  have hmeas_ball : MeasurableSet (expBall H hCl r_w) := measurableSet_expBall H hCl hrw_chart
  have hint_RH : Integrable R_H (probHaar H) :=
    hRH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit_H : (∫ u : H, R_H u ∂(probHaar H)) =
      (∫ u in expBall H hCl r_w, R_H u ∂(probHaar H)) +
        (∫ u in (expBall H hCl r_w)ᶜ, R_H u ∂(probHaar H)) :=
    (MeasureTheory.integral_add_compl hmeas_ball hint_RH).symm
  have hball_pull : (∫ u in expBall H hCl r_w, R_H u ∂(probHaar H)) =
      haarChartConst H hCl *
        ∫ ξ in Metric.ball (0 : E) r_w,
          R_H (expEucl H hCl ξ) * jacEucl H hCl ξ ∂volume := by
    rw [probHaar_expBall_eq_integral_jacobian H hCl hRH_cont hrw_pos hrw_chart,
      setIntegral_lieLebesgue_lieBall H hCl r_w]
    rfl
  -- Small-ball quadratic Laplace comparison on `Metric.ball 0 r_w`.
  have hchart_quad : ∀ ξ ∈ Metric.ball (0 : E) r_w,
      |Real.log (R_H (expEucl H hCl ξ)) - (-(a / 2) * ‖ξ‖ ^ 2)| ≤ 20 * a * r_w ^ 3 := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_zero_right] at hξ
    let w_ξ : G := (faithfulHomeomorph F).symm (expEucl H hCl ξ)
    let W_ξ : Matrix (Fin d) (Fin d) ℂ := (chartToLie H hCl ξ).1
    have hW_norm : frobNorm W_ξ = ‖ξ‖ := frobNorm_chartToLie H hCl ξ
    have hw_ρ : F.rep.ρ w_ξ = NormedSpace.exp W_ξ := by
      dsimp only [w_ξ, W_ξ]
      rw [faithfulHomeomorph_symm_expEucl_eq_expElemFaithful F ξ]
      exact rep_expElemFaithful F _ _
    obtain ⟨hew, hrw_u⟩ := single_exp_lin_fcsi hrw_pos.le (by linarith)
      (by rw [hW_norm]; exact hξ.le)
    rw [← hw_ρ] at hew hrw_u
    obtain ⟨he_vw, _⟩ := unitary_mul_lin_fcsi
      (repToUnitaryHom F.rep v₀) (repToUnitaryHom F.rep w_ξ) Y₀ W_ξ
      (by positivity : 0 ≤ 2 * (10 * M_tot)) hev₀ hew hrv₀ hrw_u
      (show frobNorm W_ξ ≤ r_w by rw [hW_norm]; exact hξ.le)
    have hvw_ρ : (repToUnitaryHom F.rep v₀ * repToUnitaryHom F.rep w_ξ).1 =
        F.rep.ρ (v₀ * w_ξ) := by rw [F.rep.ρ_mul]; rfl
    rw [hvw_ρ] at he_vw
    have he_vw_4 : frobNorm (F.rep.ρ (v₀ * w_ξ) - 1 - (Y₀ + W_ξ)) ≤ 4 * r_w ^ 2 := by
      have hr1 : 2 * (10 * M_tot) ^ 2 = 200 * M_tot ^ 2 := by ring
      have hr2 : 2 * (10 * M_tot) * r_w = 20 * (M_tot * r_w) := by ring
      linarith [sq_nonneg M_tot, sq_nonneg r_w, mul_nonneg hM_nn hrw_pos.le]
    have hpath_diff : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        |(((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₀)) -
            ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * (v₀ * w_ξ)))) -
          ((1 / 2 : ℝ) * frobNorm (Y₀ - linStapledPath (fun e ↦ (Z e).1) ℓ η σ) ^ 2 -
            (1 / 2 : ℝ) * frobNorm ((Y₀ + W_ξ) - linStapledPath (fun e ↦ (Z e).1) ℓ η σ) ^ 2)| ≤
          20 * r_w ^ 3 := fun η σ ↦ by
      let S_u := repToUnitaryHom F.rep (stapledPathHolonomy U ℓ η σ)
      let P := linStapledPath (fun e ↦ (Z e).1) ℓ η σ
      obtain ⟨heS, haP⟩ := stapledPath_lin_fcsi F U (fun e ↦ (Z e).1) hM_nn heU hrU hZ ℓ η σ
      change frobNorm (S_u.1 - 1 - P) ≤ 142 * M_tot ^ 2 at heS
      change frobNorm P ≤ 10 * M_tot at haP
      have hud_g : ∀ g : G,
          (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * g) =
            (1 / 2 : ℝ) * frobNorm (F.rep.ρ g - S_u.1) ^ 2 := fun g ↦ by
        let g_u := repToUnitaryHom F.rep g
        have h1 : (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * g) =
            unitaryDefect (S_u⁻¹ * g_u) := by
          change (d : ℝ) - (Matrix.trace ((repToUnitaryHom F.rep _).1)).re = _
          simp only [map_mul, map_inv, S_u, g_u]; rfl
        rw [h1, unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev,
          ← frobNorm_unitary_mul_left S_u ((S_u⁻¹ * g_u).1 - 1)]
        have hmul : S_u.1 * ((S_u⁻¹ * g_u).1 - 1) = g_u.1 - S_u.1 := by
          have hw : S_u.1 * (S_u⁻¹ * g_u).1 = g_u.1 := by
            change (S_u * (S_u⁻¹ * g_u)).1 = g_u.1; rw [mul_inv_cancel_left]
          rw [Matrix.mul_sub, Matrix.mul_one, hw]
        rw [hmul]; rfl
      rw [hud_g v₀, hud_g (v₀ * w_ξ)]
      -- Bound `(1/2) frobNorm (ρ v₀ - S_u)^2 - (1/2) frobNorm (Y₀ - P)^2` (`≤ 2 * r_w^3`).
      let E₁ := (F.rep.ρ v₀ - S_u.1) - (Y₀ - P)
      have hE₁_eq : E₁ = (F.rep.ρ v₀ - 1 - Y₀) - (S_u.1 - 1 - P) := by dsimp [E₁]; abel
      have hE₁_bd : frobNorm E₁ ≤ r_w ^ 2 := by
        rw [hE₁_eq]
        have ht := frobNorm_sub_le (F.rep.ρ v₀ - 1 - Y₀) (S_u.1 - 1 - P)
        have hr1 : 2 * (10 * M_tot) ^ 2 = 200 * M_tot ^ 2 := by ring
        linarith [sq_nonneg M_tot]
      have hYP_bd : frobNorm (Y₀ - P) ≤ r_w := by
        have ht := frobNorm_sub_le Y₀ P
        linarith
      have hb₁ := half_frobNorm_sq_sub_le_fcsi (F.rep.ρ v₀ - S_u.1) (Y₀ - P)
      have hb₁_le : |(1 / 2 : ℝ) * frobNorm (F.rep.ρ v₀ - S_u.1) ^ 2 -
          (1 / 2 : ℝ) * frobNorm (Y₀ - P) ^ 2| ≤ 2 * r_w ^ 3 := by
        have hsq : frobNorm ((F.rep.ρ v₀ - S_u.1) - (Y₀ - P)) ^ 2 ≤ r_w ^ 4 := by
          calc frobNorm E₁ ^ 2 ≤ (r_w ^ 2) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hE₁_bd 2
            _ = r_w ^ 4 := by ring
        have hpr : frobNorm (Y₀ - P) * frobNorm ((F.rep.ρ v₀ - S_u.1) - (Y₀ - P)) ≤ r_w ^ 3 := by
          calc frobNorm (Y₀ - P) * frobNorm E₁ ≤ r_w * r_w ^ 2 :=
                mul_le_mul hYP_bd hE₁_bd (frobNorm_nonneg _) hrw_pos.le
            _ = r_w ^ 3 := by ring
        have hr3_nn : 0 ≤ r_w ^ 3 := pow_nonneg hrw_pos.le 3
        have hr4 : r_w ^ 4 ≤ r_w ^ 3 := by
          calc r_w ^ 4 = r_w * r_w ^ 3 := by ring
            _ ≤ 1 * r_w ^ 3 := mul_le_mul_of_nonneg_right (hrw_10.trans (by norm_num)) hr3_nn
            _ = r_w ^ 3 := one_mul _
        exact hb₁.trans (by linarith)
      -- Bound the squared Frobenius norm difference by `18 * r_w ^ 3`.
      let E₂ := (F.rep.ρ (v₀ * w_ξ) - S_u.1) - ((Y₀ + W_ξ) - P)
      have hE₂_eq : E₂ = (F.rep.ρ (v₀ * w_ξ) - 1 - (Y₀ + W_ξ)) - (S_u.1 - 1 - P) := by
        dsimp [E₂]; abel
      have hE₂_bd : frobNorm E₂ ≤ 5 * r_w ^ 2 := by
        rw [hE₂_eq]
        have ht := frobNorm_sub_le (F.rep.ρ (v₀ * w_ξ) - 1 - (Y₀ + W_ξ)) (S_u.1 - 1 - P)
        linarith [sq_nonneg M_tot]
      have hYWP_bd : frobNorm ((Y₀ + W_ξ) - P) ≤ 2 * r_w := by
        have hrew : (Y₀ + W_ξ) - P = (Y₀ - P) + W_ξ := by abel
        rw [hrew]
        have ht := frobNorm_add_le (Y₀ - P) W_ξ
        rw [hW_norm] at ht
        linarith
      have hb₂ := half_frobNorm_sq_sub_le_fcsi (F.rep.ρ (v₀ * w_ξ) - S_u.1) ((Y₀ + W_ξ) - P)
      have hb₂_le : |(1 / 2 : ℝ) * frobNorm (F.rep.ρ (v₀ * w_ξ) - S_u.1) ^ 2 -
          (1 / 2 : ℝ) * frobNorm ((Y₀ + W_ξ) - P) ^ 2| ≤ 18 * r_w ^ 3 := by
        have hsq : frobNorm ((F.rep.ρ (v₀ * w_ξ) - S_u.1) - ((Y₀ + W_ξ) - P)) ^ 2 ≤
            25 * r_w ^ 4 := by
          calc frobNorm E₂ ^ 2 ≤ (5 * r_w ^ 2) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hE₂_bd 2
            _ = 25 * r_w ^ 4 := by ring
        have hpr : frobNorm ((Y₀ + W_ξ) - P) *
            frobNorm ((F.rep.ρ (v₀ * w_ξ) - S_u.1) - ((Y₀ + W_ξ) - P)) ≤ 10 * r_w ^ 3 := by
          calc frobNorm ((Y₀ + W_ξ) - P) * frobNorm E₂ ≤ (2 * r_w) * (5 * r_w ^ 2) :=
                mul_le_mul hYWP_bd hE₂_bd (frobNorm_nonneg _) (by positivity)
            _ = 10 * r_w ^ 3 := by ring
        have hr3_nn : 0 ≤ r_w ^ 3 := pow_nonneg hrw_pos.le 3
        have hr4 : r_w ^ 4 ≤ (1 / 10 : ℝ) * r_w ^ 3 := by
          calc r_w ^ 4 = r_w * r_w ^ 3 := by ring
            _ ≤ (1 / 10 : ℝ) * r_w ^ 3 := mul_le_mul_of_nonneg_right hrw_10 hr3_nn
        exact hb₂.trans (by linarith)
      have hrearr :
          ((((1 / 2 : ℝ) * frobNorm (F.rep.ρ v₀ - S_u.1) ^ 2) -
              ((1 / 2 : ℝ) * frobNorm (F.rep.ρ (v₀ * w_ξ) - S_u.1) ^ 2)) -
            ((1 / 2 : ℝ) * frobNorm (Y₀ - P) ^ 2 -
              (1 / 2 : ℝ) * frobNorm ((Y₀ + W_ξ) - P) ^ 2)) =
          ((1 / 2 : ℝ) * frobNorm (F.rep.ρ v₀ - S_u.1) ^ 2 -
              (1 / 2 : ℝ) * frobNorm (Y₀ - P) ^ 2) -
            ((1 / 2 : ℝ) * frobNorm (F.rep.ρ (v₀ * w_ξ) - S_u.1) ^ 2 -
              (1 / 2 : ℝ) * frobNorm ((Y₀ + W_ξ) - P) ^ 2) := by ring
      rw [hrearr]
      exact (abs_sub _ _).trans (by linarith)
    -- Variance identity cancels `192`-path dispersion identically!
    have hlog_eq : Real.log (R_H (expEucl H hCl ξ)) =
        (a / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₀)) -
            ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * (v₀ * w_ξ)))) := by
      dsimp [R_H, w_ξ]
      rw [hRG_eq_exp, Real.log_exp, stapledLinkAct_def, stapledLinkAct_def, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hvar_eq : -(a / 2) * ‖ξ‖ ^ 2 =
        (a / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((1 / 2 : ℝ) * frobNorm (Y₀ - linStapledPath (fun e ↦ (Z e).1) ℓ η σ) ^ 2 -
            (1 / 2 : ℝ) * frobNorm ((Y₀ + W_ξ) - linStapledPath (fun e ↦ (Z e).1) ℓ η σ) ^ 2) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hv1 := stapled_path_frob_variance_identity (fun e ↦ (Z e).1) ℓ Y₀
      have hv2 := stapled_path_frob_variance_identity (fun e ↦ (Z e).1) ℓ (Y₀ + W_ξ)
      have hsub1 : Y₀ - linStapledAvg (fun e ↦ (Z e).1) ℓ = 0 := sub_self Y₀
      have hsub2 : (Y₀ + W_ξ) - linStapledAvg (fun e ↦ (Z e).1) ℓ = W_ξ := by dsimp [Y₀]; abel
      rw [hsub1, frobNorm_zero, zero_pow two_ne_zero, zero_add] at hv1
      rw [hsub2, hW_norm] at hv2
      linear_combination (a / 2) * hv2 - (a / 2) * hv1
    rw [hlog_eq, hvar_eq, ← mul_sub, abs_mul, abs_of_pos (div_pos ha (by norm_num))]
    simp only [← Finset.sum_sub_distrib]
    calc (a / 192 : ℝ) * |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), _|
        ≤ (a / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), (20 * r_w ^ 3) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦
                hpath_diff η σ)))
            (by positivity)
      _ = 20 * a * r_w ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          ring
  -- Integrability on `Metric.ball 0 r_w`.
  have : IsFiniteMeasure ((volume : Measure E).restrict (Metric.ball (0 : E) r_w)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact measure_ball_lt_top⟩
  have hint_gauss : IntegrableOn (fun ξ : E ↦ Real.exp (-(a / 2) * ‖ξ‖ ^ 2))
      (Metric.ball 0 r_w) volume := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg ‖ξ‖))
  obtain ⟨MRH, hMRH⟩ := isCompact_univ.exists_bound_of_continuousOn hRH_cont.continuousOn
  have hint_ball : IntegrableOn (fun ξ : E ↦ R_H (expEucl H hCl ξ) * jacEucl H hCl ξ)
      (Metric.ball 0 r_w) volume := by
    refine Integrable.mono' (integrable_const (|MRH| + 1))
      ((hRH_cont.comp (continuous_expEucl H hCl)).mul
        (continuous_jacEucl H hCl)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |R_H (expEucl H hCl ξ)| ≤ MRH := by
      simpa [Real.norm_eq_abs] using hMRH _ (Set.mem_univ _)
    have hb2 : |jacEucl H hCl ξ| ≤ 1 := by
      have hsq := haarExpJacobian_sq_le_one (chartToLie H hCl ξ)
      have habs : |jacEucl H hCl ξ| ^ 2 ≤ 1 := by rw [sq_abs]; exact hsq
      by_contra hgt; push Not at hgt
      have hgt2 := pow_lt_pow_left₀ hgt (by norm_num) two_ne_zero
      linarith
    exact (mul_le_of_le_one_right (abs_nonneg _) hb2).trans
      (hb1.trans (by linarith [le_abs_self MRH]))
  -- Prove lower and upper bounds.
  refine ⟨?_, ?_⟩
  · have hcompl_nn : 0 ≤ ∫ u in (expBall H hCl r_w)ᶜ, R_H u ∂(probHaar H) :=
      setIntegral_nonneg hmeas_ball.compl fun u _ ↦ (hRH_pos u).le
    have hmono_in : (1 / 2 : ℝ) ^ (lieDimSubgroup H hCl) * Real.exp (-20 * a * r_w ^ 3) * I_gauss ≤
        ∫ ξ in Metric.ball (0 : E) r_w, R_H (expEucl H hCl ξ) * jacEucl H hCl ξ ∂volume := by
      dsimp [I_gauss]
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (hint_gauss.const_mul _) hint_ball
        Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
      have hlog_lb := (abs_le.mp (hchart_quad ξ hξ)).1
      have hR_lb : Real.exp (-(a / 2) * ‖ξ‖ ^ 2 - 20 * a * r_w ^ 3) ≤ R_H (expEucl H hCl ξ) := by
        rw [← Real.exp_log (hRH_pos (expEucl H hCl ξ))]
        exact Real.exp_le_exp.mpr (by linarith)
      have hJ_lb : (1 / 2 : ℝ) ^ (lieDimSubgroup H hCl) ≤ jacEucl H hCl ξ := by
        unfold jacEucl
        refine inv_two_pow_le_haarExpJacobian ?_
        rw [frobNorm_chartToLie]
        rw [Metric.mem_ball, dist_zero_right] at hξ
        linarith
      calc (1 / 2 : ℝ) ^ (lieDimSubgroup H hCl) * Real.exp (-20 * a * r_w ^ 3) *
              Real.exp (-(a / 2) * ‖ξ‖ ^ 2)
          = Real.exp (-(a / 2) * ‖ξ‖ ^ 2 - 20 * a * r_w ^ 3) *
              (1 / 2 : ℝ) ^ (lieDimSubgroup H hCl) := by
            rw [mul_assoc, ← Real.exp_add,
              show -20 * a * r_w ^ 3 + -(a / 2) * ‖ξ‖ ^ 2 =
                -(a / 2) * ‖ξ‖ ^ 2 - 20 * a * r_w ^ 3 by ring,
              mul_comm]
        _ ≤ R_H (expEucl H hCl ξ) * jacEucl H hCl ξ :=
            mul_le_mul hR_lb hJ_lb (by positivity) (hRH_pos _).le
    rw [hrec_H, hsplit_H, hball_pull]
    have hm := mul_le_mul_of_nonneg_left hmono_in (haarChartConst_pos H hCl).le
    linarith
  · -- Exterior bound: on `(expBall H hCl r_w)ᶜ`, `R_H u ≤ Real.exp (-(a / 40) * r_w ^ 2)`.
    have hext_pt : ∀ u ∈ (expBall H hCl r_w)ᶜ, R_H u ≤ Real.exp (-(a / 40) * r_w ^ 2) := by
      intro u hu_not
      let w : G := (faithfulHomeomorph F).symm u
      have hw_not : faithfulOnto F w ∉ expBall H hCl r_w := by
        have hfw : faithfulOnto F w = u :=
          (MulEquiv.ofBijective (faithfulOnto F) (bijective_faithfulOnto F)).apply_symm_apply u
        rwa [hfw]
      have hw_fn : (1 / 2 : ℝ) * r_w ≤ frobNorm (F.rep.ρ w - 1) := by
        have hfl := hext_floor w hw_not
        have hud : (d : ℝ) - F.wilsonPlaq w = (1 / 2 : ℝ) * frobNorm (F.rep.ρ w - 1) ^ 2 := by
          rw [frobNorm_sub_rev]
          exact unitaryDefect_eq_half_frobNorm_sub_sq (repToUnitaryHom F.rep w)
        rw [hud] at hfl
        by_contra hlt; push Not at hlt
        have hlt2 := pow_lt_pow_left₀ hlt (frobNorm_nonneg _) two_ne_zero
        have hrew : ((1 / 2 : ℝ) * r_w) ^ 2 = (1 / 4 : ℝ) * r_w ^ 2 := by ring
        linarith
      have hpath_ext : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
          (((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₀)) -
            ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * (v₀ * w)))) ≤
            -(1 / 40 : ℝ) * r_w ^ 2 := fun η σ ↦ by
        let S_u := repToUnitaryHom F.rep (stapledPathHolonomy U ℓ η σ)
        have hud_g : ∀ g : G,
            (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * g) =
              (1 / 2 : ℝ) * frobNorm (F.rep.ρ g - S_u.1) ^ 2 := fun g ↦ by
          let g_u := repToUnitaryHom F.rep g
          have h1 : (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * g) =
              unitaryDefect (S_u⁻¹ * g_u) := by
            change (d : ℝ) - (Matrix.trace ((repToUnitaryHom F.rep _).1)).re = _
            simp only [map_mul, map_inv, S_u, g_u]; rfl
          rw [h1, unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev,
            ← frobNorm_unitary_mul_left S_u ((S_u⁻¹ * g_u).1 - 1)]
          have hmul : S_u.1 * ((S_u⁻¹ * g_u).1 - 1) = g_u.1 - S_u.1 := by
            have hw1 : S_u.1 * (S_u⁻¹ * g_u).1 = g_u.1 := by
              change (S_u * (S_u⁻¹ * g_u)).1 = g_u.1; rw [mul_inv_cancel_left]
            rw [Matrix.mul_sub, Matrix.mul_one, hw1]
          rw [hmul]; rfl
        rw [hud_g v₀, hud_g (v₀ * w)]
        have hvS_22 : frobNorm (F.rep.ρ v₀ - S_u.1) ≤ (1 / 5 : ℝ) * r_w := by
          have hsp : F.rep.ρ v₀ - S_u.1 = (F.rep.ρ v₀ - 1) - (S_u.1 - 1) := by abel
          rw [hsp]
          have ht := frobNorm_sub_le (F.rep.ρ v₀ - 1) (S_u.1 - 1)
          have hs11 : frobNorm (S_u.1 - 1) ≤ 11 * M_tot := hS_11 η σ
          linarith
        have hvwS_lb : (3 / 10 : ℝ) * r_w ≤ frobNorm (F.rep.ρ (v₀ * w) - S_u.1) := by
          have hsp : (repToUnitaryHom F.rep v₀).1 * (F.rep.ρ w - 1) =
              (F.rep.ρ (v₀ * w) - S_u.1) - (F.rep.ρ v₀ - S_u.1) := by
            change F.rep.ρ v₀ * (F.rep.ρ w - 1) = _
            rw [F.rep.ρ_mul]; noncomm_ring
          have ht := frobNorm_sub_le (F.rep.ρ (v₀ * w) - S_u.1) (F.rep.ρ v₀ - S_u.1)
          rw [← hsp, frobNorm_unitary_mul_left (repToUnitaryHom F.rep v₀)] at ht
          linarith
        have hsq1 := pow_le_pow_left₀ (frobNorm_nonneg _) hvS_22 2
        have hsq2 := pow_le_pow_left₀ (by positivity) hvwS_lb 2
        have hr1 : ((1 / 5 : ℝ) * r_w) ^ 2 = (1 / 25 : ℝ) * r_w ^ 2 := by ring
        have hr2 : ((3 / 10 : ℝ) * r_w) ^ 2 = (9 / 100 : ℝ) * r_w ^ 2 := by ring
        linarith
      dsimp [R_H, w]
      rw [hRG_eq_exp]
      refine Real.exp_le_exp.mpr ?_
      rw [stapledLinkAct_def, stapledLinkAct_def, ← mul_sub, ← Finset.sum_sub_distrib]
      have hinner_s : ∀ η ∈ faceOffsets4D ℓ.2,
          (∑ σ : Equiv.Perm (Fin 4), F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * (v₀ * w))) -
            (∑ σ : Equiv.Perm (Fin 4), F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₀)) =
          ∑ σ : Equiv.Perm (Fin 4),
            (((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₀)) -
              ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * (v₀ * w)))) := by
        intro η _; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hinner_s]
      calc (a / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), _
          ≤ (a / 192 : ℝ) * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
              (-(1 / 40 : ℝ) * r_w ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦ hpath_ext η σ)
              (by positivity)
        _ = -(a / 40) * r_w ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
              nsmul_eq_mul]
            ring
    have hext_int : (∫ u in (expBall H hCl r_w)ᶜ, R_H u ∂(probHaar H)) ≤
        Real.exp (-(a / 40) * r_w ^ 2) := by
      calc (∫ u in (expBall H hCl r_w)ᶜ, R_H u ∂(probHaar H))
          ≤ ∫ _u in (expBall H hCl r_w)ᶜ, Real.exp (-(a / 40) * r_w ^ 2) ∂(probHaar H) :=
            setIntegral_mono_on hint_RH.integrableOn (integrable_const _).integrableOn
              hmeas_ball.compl hext_pt
        _ = (probHaar H).real (expBall H hCl r_w)ᶜ * Real.exp (-(a / 40) * r_w ^ 2) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * Real.exp (-(a / 40) * r_w ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [measureReal_def]
            have hle1 : probHaar H (expBall H hCl r_w)ᶜ ≤ 1 := by
              calc probHaar H (expBall H hCl r_w)ᶜ ≤ probHaar H Set.univ :=
                    measure_mono (Set.subset_univ _)
                _ = 1 := measure_univ
            exact ENNReal.toReal_mono ENNReal.one_ne_top hle1
        _ = Real.exp (-(a / 40) * r_w ^ 2) := one_mul _
    have hmono_ub :
        (∫ ξ in Metric.ball (0 : E) r_w, R_H (expEucl H hCl ξ) * jacEucl H hCl ξ ∂volume) ≤
        Real.exp (20 * a * r_w ^ 3) * I_gauss := by
      dsimp [I_gauss]
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on hint_ball (hint_gauss.const_mul _)
        Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
      have hlog_ub := (abs_le.mp (hchart_quad ξ hξ)).2
      have hR_ub : R_H (expEucl H hCl ξ) ≤ Real.exp (-(a / 2) * ‖ξ‖ ^ 2 + 20 * a * r_w ^ 3) := by
        rw [← Real.exp_log (hRH_pos (expEucl H hCl ξ))]
        exact Real.exp_le_exp.mpr (by linarith)
      obtain ⟨hJ_pos, hJ_ub⟩ := haarExpJacobian_le_one (X := chartToLie H hCl ξ) (by
        rw [frobNorm_chartToLie]
        rw [Metric.mem_ball, dist_zero_right] at hξ
        linarith)
      calc R_H (expEucl H hCl ξ) * jacEucl H hCl ξ
          ≤ Real.exp (-(a / 2) * ‖ξ‖ ^ 2 + 20 * a * r_w ^ 3) * 1 :=
            mul_le_mul hR_ub hJ_ub hJ_pos.le (Real.exp_pos _).le
        _ = Real.exp (20 * a * r_w ^ 3) * Real.exp (-(a / 2) * ‖ξ‖ ^ 2) := by
            rw [mul_one, Real.exp_add]; ring
    rw [hrec_H, hsplit_H, hball_pull]
    have hm := mul_le_mul_of_nonneg_left hmono_ub (haarChartConst_pos H hCl).le
    linarith


/-! ## Section 3 (`FCSI3`): Multi-Component Gaussian Schur Pushforward & Curved Saddle Sandwich -/

/-- Canonical isometric linear map from `EuclideanSpace ℝ (Fin d_G)` into `F.lieAlg`
    (`d_G := lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)`). -/
def chartToFaithfulLie {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (v : EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    F.lieAlg :=
  ⟨(chartToLie (faithfulRange F) (isClosed_faithfulRange F) v).1,
    (faithfulGaugeCarrier_lieAlg_eq_lieTangent F).symm ▸
      (chartToLie (faithfulRange F) (isClosed_faithfulRange F) v).2⟩

@[simp]
private lemma frobNorm_chartToFaithfulLie_fcsi
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (v : EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    frobNorm (chartToFaithfulLie F v).1 = ‖v‖ :=
  frobNorm_chartToLie (faithfulRange F) (isClosed_faithfulRange F) v

private lemma frobInner_polarization_fcsi {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A + B) ^ 2 - frobNorm (A - B) ^ 2 = 4 * frobInner A B := by
  rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq,
    frobInner_apply_sum, frobInner_apply_sum, frobInner_apply_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

private lemma frobInner_chartToLie_eq_sum_ofLp_fcsi
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (u v : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))) :
    frobInner (chartToLie H hCl u).1 (chartToLie H hCl v).1 =
      ∑ c : Fin (lieDimSubgroup H hCl), u.ofLp c * v.ofLp c := by
  have hp := frobInner_polarization_fcsi (chartToLie H hCl u).1 (chartToLie H hCl v).1
  have hadd : (chartToLie H hCl u).1 + (chartToLie H hCl v).1 = (chartToLie H hCl (u + v)).1 := by
    rw [map_add]; rfl
  have hsub : (chartToLie H hCl u).1 - (chartToLie H hCl v).1 = (chartToLie H hCl (u - v)).1 := by
    rw [map_sub]; rfl
  rw [hadd, hsub, frobNorm_chartToLie, frobNorm_chartToLie,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_sub_distrib] at hp
  have heucl : (∑ c : Fin (lieDimSubgroup H hCl),
        (((u + v).ofLp c) ^ 2 - ((u - v).ofLp c) ^ 2)) =
      4 * ∑ c : Fin (lieDimSubgroup H hCl), u.ofLp c * v.ofLp c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.sub_apply]
    ring
  linarith

private lemma matrixQuadForm_eq_sum_frobInner_fcsi
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {F : FaithfulGaugeCarrier G d} {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (Φ : ι → F.lieAlg) :
    matrixQuadForm M Φ = ∑ i : ι, ∑ j : ι, M i j * frobInner (Φ i).1 (Φ j).1 := by
  unfold matrixQuadForm quadFormMat
  let F_ijrs : ι → ι → Fin d → Fin d → ℝ := fun i j r s ↦
    M i j * (((Φ i).1 r s).re * ((Φ j).1 r s).re + ((Φ i).1 r s).im * ((Φ j).1 r s).im)
  have h1 : ∀ (r s : Fin d),
      (∑ i : ι, ∑ j : ι, ((Φ i).1 r s).re * M i j * ((Φ j).1 r s).re) +
        (∑ i : ι, ∑ j : ι, ((Φ i).1 r s).im * M i j * ((Φ j).1 r s).im) =
      ∑ i : ι, ∑ j : ι, F_ijrs i j r s := by
    intro r s
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [F_ijrs]; ring
  simp_rw [h1]
  have h2 : ∀ i j : ι,
      M i j * frobInner (Φ i).1 (Φ j).1 = ∑ r : Fin d, ∑ s : Fin d, F_ijrs i j r s := by
    intro i j
    rw [frobInner_apply_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
  simp_rw [h2]
  have hswap_s : ∀ r : Fin d,
      (∑ s : Fin d, ∑ i : ι, ∑ j : ι, F_ijrs i j r s) =
        ∑ i : ι, ∑ j : ι, ∑ s : Fin d, F_ijrs i j r s :=
    fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  simp_rw [hswap_s]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

private lemma matrixQuadForm_chartToFaithfulLie_eq_sum_fcsi
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ)
    (ξ : ι → EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    matrixQuadForm M (fun i ↦ chartToFaithfulLie F (ξ i)) =
      ∑ c : Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)),
        quadFormMat M (fun i ↦ (ξ i).ofLp c) := by
  rw [matrixQuadForm_eq_sum_frobInner_fcsi]
  have hpt : ∀ i j : ι,
      frobInner (chartToFaithfulLie F (ξ i)).1 (chartToFaithfulLie F (ξ j)).1 =
        ∑ c, (ξ i).ofLp c * (ξ j).ofLp c := fun i j ↦
    frobInner_chartToLie_eq_sum_ofLp_fcsi (faithfulRange F) (isClosed_faithfulRange F) (ξ i) (ξ j)
  simp_rw [hpt, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  unfold quadFormMat
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private def flipArrowMeasEquiv_fcsi (I : Type*) [Fintype I] (m : ℕ) :
    (I → Fin m → ℝ) ≃ᵐ (Fin m → I → ℝ) :=
  (Homeomorph.mk
    { toFun := fun f c i ↦ f i c
      invFun := fun g i c ↦ g c i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (continuous_pi fun c ↦ continuous_pi fun i ↦ (continuous_apply c).comp (continuous_apply i))
    (continuous_pi fun i ↦ continuous_pi fun c ↦
      (continuous_apply i).comp (continuous_apply c))).toMeasurableEquiv

private lemma measurePreserving_flipArrow_fcsi (I : Type*) [Fintype I] :
    ∀ m : ℕ, MeasurePreserving (flipArrowMeasEquiv_fcsi I m) volume volume
  | 0 => by
      let e1 : (I → Fin 0 → ℝ) ≃ᵐ Unit := MeasurableEquiv.ofUniqueOfUnique (I → Fin 0 → ℝ) Unit
      let e2 : (Fin 0 → I → ℝ) ≃ᵐ Unit := MeasurableEquiv.ofUniqueOfUnique (Fin 0 → I → ℝ) Unit
      have hm1 : MeasurePreserving e1 volume (Measure.dirac ()) := by
        refine ⟨e1.measurable, ?_⟩
        have huniv1 : (volume : Measure (I → Fin 0 → ℝ)) Set.univ = 1 := by
          change (Measure.pi fun _ : I ↦ (volume : Measure (Fin 0 → ℝ))) Set.univ = 1
          rw [Measure.pi_univ]
          refine Finset.prod_eq_one fun _ _ ↦ ?_
          change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
          rw [Measure.pi_univ]; simp
        ext s hs
        rw [Measure.map_apply e1.measurable hs, Measure.dirac_apply' () hs]
        by_cases hmem : () ∈ s
        · have hpre : e1 ⁻¹' s = Set.univ := Set.eq_univ_of_forall fun _ ↦ hmem
          rw [hpre, huniv1, Set.indicator_of_mem hmem, Pi.one_apply]
        · have hpre : e1 ⁻¹' s = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ hmem h
          simp [hpre, hmem]
      have hm2 : MeasurePreserving e2 volume (Measure.dirac ()) :=
        MeasureTheory.volume_preserving_pi_empty (fun _ : Fin 0 ↦ I → ℝ)
      have hcomp : flipArrowMeasEquiv_fcsi I 0 = e1.trans e2.symm := by
        ext f i; exact Fin.elim0 i
      rw [hcomp]
      exact hm2.symm.comp hm1
  | m + 1 => by
      let s1 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hms1 : MeasurePreserving s1 volume volume :=
        MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0
      let p1 : (I → Fin (m + 1) → ℝ) ≃ᵐ (I → ℝ × (Fin m → ℝ)) :=
        MeasurableEquiv.arrowCongr' (Equiv.refl I) s1
      have hmp1 : MeasurePreserving p1 volume volume :=
        MeasureTheory.volume_preserving_arrowCongr' (Equiv.refl I) s1 hms1
      let p2 : (I → ℝ × (Fin m → ℝ)) ≃ᵐ (I → ℝ) × (I → Fin m → ℝ) :=
        MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin m → ℝ) I
      have hmp2 : MeasurePreserving p2 volume volume :=
        MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin m → ℝ) I
      let p3 : (I → ℝ) × (I → Fin m → ℝ) ≃ᵐ (I → ℝ) × (Fin m → I → ℝ) :=
        (MeasurableEquiv.refl (I → ℝ)).prodCongr (flipArrowMeasEquiv_fcsi I m)
      have hmp3 : MeasurePreserving p3 volume volume :=
        (MeasurePreserving.id volume).prod (measurePreserving_flipArrow_fcsi I m)
      let s2 : (Fin (m + 1) → I → ℝ) ≃ᵐ (I → ℝ) × (Fin m → I → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ I → ℝ) 0
      have hms2 : MeasurePreserving s2 volume volume :=
        MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ (volume : Measure (I → ℝ))) 0
      have hfn :
          (flipArrowMeasEquiv_fcsi I (m + 1) : (I → Fin (m + 1) → ℝ) → (Fin (m + 1) → I → ℝ)) =
          s2.symm ∘ p3 ∘ p2 ∘ p1 := by
        funext f c i
        exact Fin.cases rfl (fun _ ↦ rfl) c
      change MeasurePreserving
        (flipArrowMeasEquiv_fcsi I (m + 1) : (I → Fin (m + 1) → ℝ) → (Fin (m + 1) → I → ℝ))
        volume volume
      rw [hfn]
      exact hms2.symm.comp (hmp3.comp (hmp2.comp hmp1))

/-- **`FCSI3a` (`faithful_multicomp_schur_gaussian_pushforward`):**
    Orthonormal `lieBasis H hCl` Parseval + Fubini evaluation of the `d_G`-component Gaussian Schur
    pushforward on `(Site4D Nc × CellNonTreeIdx) → EuclideanSpace ℝ (Fin d_G)`, together with
    two-sided small-ball `{ ∀ i, ‖ξ i‖ < r_fluct }` truncated Gaussian bounds at sharp coercivity
    `sharpNonTreeCoercivityConst a₀`. -/
theorem faithful_multicomp_schur_gaussian_pushforward
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {a₀ β : ℝ} (ha₀ : 0 < a₀) (hβ : 0 < β)
    (B : Link4D Nc → F.lieAlg) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let d_G := lieDimSubgroup H hCl
    let E := EuclideanSpace ℝ (Fin d_G)
    let I := Site4D Nc × CellNonTreeIdx
    0 < (multidimGaussZ (β • nonTreeHessMat Nc a₀)) ^ d_G ∧
    (∫ ξ : I → E,
        Real.exp (-(β / 2) * (matrixQuadForm (schurCoarseMat Nc a₀) B +
          matrixQuadForm (nonTreeHessMat Nc a₀) (fun i ↦ chartToFaithfulLie F (ξ i))))) =
      (multidimGaussZ (β • nonTreeHessMat Nc a₀)) ^ d_G *
        Real.exp (-(β / 2) * matrixQuadForm (schurCoarseMat Nc a₀) B) ∧
    (∀ {r_fluct : ℝ}, 0 < r_fluct →
      (max 0 (1 - 98 * (Fintype.card (Site4D Nc) : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * (β * sharpNonTreeCoercivityConst a₀) *
            (r_fluct ^ 2 / ((d_G : ℝ) + 1))))) ^ d_G *
        ((multidimGaussZ (β • nonTreeHessMat Nc a₀)) ^ d_G *
          Real.exp (-(β / 2) * matrixQuadForm (schurCoarseMat Nc a₀) B)) ≤
        (∫ ξ in { ξ : I → E | ∀ i : I, ‖ξ i‖ < r_fluct },
          Real.exp (-(β / 2) * (matrixQuadForm (schurCoarseMat Nc a₀) B +
            matrixQuadForm (nonTreeHessMat Nc a₀) (fun i ↦ chartToFaithfulLie F (ξ i))))) ∧
      (∫ ξ in { ξ : I → E | ∀ i : I, ‖ξ i‖ < r_fluct },
          Real.exp (-(β / 2) * (matrixQuadForm (schurCoarseMat Nc a₀) B +
            matrixQuadForm (nonTreeHessMat Nc a₀) (fun i ↦ chartToFaithfulLie F (ξ i))))) ≤
        (multidimGaussZ (β • nonTreeHessMat Nc a₀)) ^ d_G *
          Real.exp (-(β / 2) * matrixQuadForm (schurCoarseMat Nc a₀) B)) := by
  intro H hCl d_G E I
  let Q : Matrix I I ℝ := β • nonTreeHessMat Nc a₀
  have hQ_herm : Q.IsHermitian := by
    change (β • nonTreeHessMat Nc a₀)ᴴ = β • nonTreeHessMat Nc a₀
    rw [Matrix.conjTranspose_smul, (nonTreeHessMat_isHermitian Nc a₀).eq, star_trivial]
  have hc_pos : 0 < sharpNonTreeCoercivityConst a₀ := lt_min (by norm_num) (by linarith)
  have hcoerc_Q : ∀ φ : I → ℝ,
      (β * sharpNonTreeCoercivityConst a₀) * (∑ i : I, (φ i) ^ 2) ≤ quadFormMat Q φ := by
    intro φ
    have hq_smul : quadFormMat Q φ = β * quadFormMat (nonTreeHessMat Nc a₀) φ := by
      unfold quadFormMat Q
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.smul_apply, smul_eq_mul]; ring
    rw [hq_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (quadFormMat_nonTreeHessMat_ge_sharpCoercivity ha₀ φ) hβ.le
  obtain ⟨_, hint_1d, _⟩ := gaussian_multidim_integral_eq_det Q hQ_herm
    (mul_pos hβ hc_pos) hcoerc_Q
  obtain ⟨hZ_pos, _, _⟩ := schurCoarseMat_gaussian_integral_pushforward (Nc := Nc) ha₀ hβ
    (fun _ ↦ 0)
  have hZd_pos : 0 < (multidimGaussZ Q) ^ d_G := pow_pos hZ_pos d_G
  -- Measure-preserving isomorphism `(I → E) ≃ᵐ (Fin d_G → I → ℝ)`.
  let me_eucl : E ≃ᵐ (Fin d_G → ℝ) :=
    (EuclideanSpace.equiv (Fin d_G) ℝ).toHomeomorph.toMeasurableEquiv
  have hmp_eucl : MeasurePreserving me_eucl volume volume :=
    PiLp.volume_preserving_ofLp (Fin d_G)
  let me_step1 : (I → E) ≃ᵐ (I → Fin d_G → ℝ) :=
    MeasurableEquiv.arrowCongr' (Equiv.refl I) me_eucl
  have hmp_step1 : MeasurePreserving me_step1 volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' (Equiv.refl I) me_eucl hmp_eucl
  let me_tot : (I → E) ≃ᵐ (Fin d_G → I → ℝ) :=
    me_step1.trans (flipArrowMeasEquiv_fcsi I d_G)
  have hmp_tot : MeasurePreserving me_tot volume volume :=
    (measurePreserving_flipArrow_fcsi I d_G).comp hmp_step1
  have hme_apply : ∀ ξ : I → E, me_tot ξ = fun c i ↦ (ξ i).ofLp c := fun _ ↦ rfl
  have hq_smul_all : ∀ φ : I → ℝ,
      -(β / 2) * quadFormMat (nonTreeHessMat Nc a₀) φ = -(1 / 2 : ℝ) * quadFormMat Q φ := by
    intro φ
    unfold quadFormMat Q
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  set C_B : ℝ := Real.exp (-(β / 2) * matrixQuadForm (schurCoarseMat Nc a₀) B)
  have hCB_pos : 0 < C_B := Real.exp_pos _
  let g_fluct : (I → E) → ℝ := fun ξ ↦
    Real.exp (-(β / 2) * matrixQuadForm (nonTreeHessMat Nc a₀)
      (fun i ↦ chartToFaithfulLie F (ξ i)))
  let g_prod : (Fin d_G → I → ℝ) → ℝ := fun Φ ↦
    ∏ c : Fin d_G, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (Φ c))
  have hg_eq : ∀ ξ : I → E, g_fluct ξ = g_prod (me_tot ξ) := fun ξ ↦ by
    dsimp [g_fluct, g_prod]
    rw [matrixQuadForm_chartToFaithfulLie_eq_sum_fcsi, Finset.mul_sum, Real.exp_sum, hme_apply]
    exact Finset.prod_congr rfl fun c _ ↦ by rw [hq_smul_all]
  have hint_prod : Integrable g_prod volume :=
    Integrable.fintype_prod
      (f := fun (_c : Fin d_G) (φ : I → ℝ) ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q φ))
      (μ := fun _ ↦ volume) fun _ ↦ hint_1d
  have hint_fluct : Integrable g_fluct volume := by
    have hcomp : g_fluct = g_prod ∘ me_tot := funext hg_eq
    rw [hcomp]
    exact (hmp_tot.integrable_comp_emb me_tot.measurableEmbedding).mpr hint_prod
  have hfull_fluct : (∫ ξ : I → E, g_fluct ξ) = (multidimGaussZ Q) ^ d_G := by
    have hcomp : (∫ ξ : I → E, g_fluct ξ) = ∫ Φ : Fin d_G → I → ℝ, g_prod Φ := by
      simp_rw [hg_eq]
      exact hmp_tot.integral_comp me_tot.measurableEmbedding g_prod
    rw [hcomp]
    dsimp [g_prod]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun (_c : Fin d_G) (φ : I → ℝ) ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q φ))]
    change (∏ _c : Fin d_G, multidimGaussZ Q) = _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsplit_B : ∀ ξ : I → E,
      Real.exp (-(β / 2) * (matrixQuadForm (schurCoarseMat Nc a₀) B +
          matrixQuadForm (nonTreeHessMat Nc a₀) (fun i ↦ chartToFaithfulLie F (ξ i)))) =
        C_B * g_fluct ξ := fun ξ ↦ by
    dsimp [C_B, g_fluct]; rw [mul_add, Real.exp_add]
  have hfull_all : (∫ ξ : I → E,
        Real.exp (-(β / 2) * (matrixQuadForm (schurCoarseMat Nc a₀) B +
          matrixQuadForm (nonTreeHessMat Nc a₀) (fun i ↦ chartToFaithfulLie F (ξ i))))) =
      (multidimGaussZ Q) ^ d_G * C_B := by
    simp_rw [hsplit_B]
    rw [MeasureTheory.integral_const_mul, hfull_fluct, mul_comm]
  refine ⟨hZd_pos, hfull_all, fun {r_fluct} hrf ↦ ?_⟩
  let S_ball : Set (I → E) := { ξ : I → E | ∀ i : I, ‖ξ i‖ < r_fluct }
  have hS_ball_eq : S_ball = Set.univ.pi (fun _ : I ↦ Metric.ball (0 : E) r_fluct) := by
    ext ξ; simp only [S_ball, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball, dist_zero_right]
  have hS_ball_meas : MeasurableSet S_ball := by
    rw [hS_ball_eq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  -- Upper bound on `S_ball` by positivity of the Gaussian integrand.
  have hub : (∫ ξ in S_ball,
        Real.exp (-(β / 2) * (matrixQuadForm (schurCoarseMat Nc a₀) B +
          matrixQuadForm (nonTreeHessMat Nc a₀) (fun i ↦ chartToFaithfulLie F (ξ i))))) ≤
      (multidimGaussZ Q) ^ d_G * C_B := by
    rw [← hfull_all]
    exact setIntegral_le_integral (hint_fluct.const_mul C_B |>.congr
      (Eventually.of_forall fun ξ ↦ (hsplit_B ξ).symm))
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  -- Lower bound via inscribed hypercube of half-side `r_cube := r_fluct / √(d_G + 1)`.
  let r_cube : ℝ := r_fluct / Real.sqrt ((d_G : ℝ) + 1)
  have hd1_pos : (0 : ℝ) < (d_G : ℝ) + 1 := by positivity
  have hrcube_pos : 0 < r_cube := div_pos hrf (Real.sqrt_pos.mpr hd1_pos)
  have hrcube_sq : r_cube ^ 2 = r_fluct ^ 2 / ((d_G : ℝ) + 1) := by
    dsimp [r_cube]; rw [div_pow, Real.sq_sqrt hd1_pos.le]
  let S_1d : Set (I → ℝ) := SmallCube I r_cube
  have hS1d_meas : MeasurableSet S_1d := by
    have heq1d : S_1d = Set.univ.pi (fun _ : I ↦ Set.Icc (-r_cube) r_cube) := by
      ext φ; simp only [S_1d, SmallCube, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    rw [heq1d]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let P_cube : Set (Fin d_G → I → ℝ) := Set.univ.pi (fun _ : Fin d_G ↦ S_1d)
  have hPcube_meas : MeasurableSet P_cube := MeasurableSet.univ_pi fun _ ↦ hS1d_meas
  let S_inscr : Set (I → E) := me_tot ⁻¹' P_cube
  have hSinscr_meas : MeasurableSet S_inscr := hPcube_meas.preimage me_tot.measurable
  have hSinscr_sub : S_inscr ⊆ S_ball := by
    intro ξ hξ i
    have hcoord : ∀ c : Fin d_G, |(ξ i).ofLp c| ≤ r_cube := fun c ↦ by
      have hm : me_tot ξ ∈ P_cube := hξ
      have hc := hm c (Set.mem_univ c) i
      rwa [hme_apply] at hc
    have hnorm_sq : ‖ξ i‖ ^ 2 < r_fluct ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc (∑ c : Fin d_G, ((ξ i).ofLp c) ^ 2)
          ≤ ∑ _c : Fin d_G, r_cube ^ 2 := Finset.sum_le_sum fun c _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord c) 2
        _ = (d_G : ℝ) * r_cube ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (d_G : ℝ) / ((d_G : ℝ) + 1) * r_fluct ^ 2 := by rw [hrcube_sq]; ring
        _ < 1 * r_fluct ^ 2 := by
            refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hrf)
            rw [div_lt_one hd1_pos]; linarith
        _ = r_fluct ^ 2 := one_mul _
    nlinarith [norm_nonneg (ξ i)]
  have hinscr_le_ball :
      (∫ ξ in S_inscr, g_fluct ξ) ≤ ∫ ξ in S_ball, g_fluct ξ :=
    setIntegral_mono_set hint_fluct.integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hSinscr_sub.eventuallyLE
  have hinscr_eq_prod :
      (∫ ξ in S_inscr, g_fluct ξ) =
        ∏ _c : Fin d_G, ∫ φ in S_1d, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q φ) := by
    rw [← MeasureTheory.integral_indicator hSinscr_meas]
    have hind_comp : ∀ ξ : I → E,
        S_inscr.indicator g_fluct ξ = P_cube.indicator g_prod (me_tot ξ) := fun ξ ↦ by
      by_cases hξ : ξ ∈ S_inscr
      · have h2 : me_tot ξ ∈ P_cube := hξ
        rw [Set.indicator_of_mem hξ, Set.indicator_of_mem h2, hg_eq]
      · have h2 : me_tot ξ ∉ P_cube := hξ
        rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem h2]
    simp_rw [hind_comp]
    rw [hmp_tot.integral_comp me_tot.measurableEmbedding (P_cube.indicator g_prod)]
    have hind_prod : ∀ Φ : Fin d_G → I → ℝ,
        P_cube.indicator g_prod Φ =
          ∏ c : Fin d_G, S_1d.indicator (fun φ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q φ)) (Φ c) :=
      fun Φ ↦ by
        by_cases hΦ : Φ ∈ P_cube
        · rw [Set.indicator_of_mem hΦ]
          refine Finset.prod_congr rfl fun c _ ↦ ?_
          rw [Set.indicator_of_mem (hΦ c (Set.mem_univ c))]
        · rw [Set.indicator_of_notMem hΦ]
          have hnot : ¬ ∀ c : Fin d_G, Φ c ∈ S_1d := fun hall ↦ hΦ fun c _ ↦ hall c
          push Not at hnot
          obtain ⟨c₀, hc₀⟩ := hnot
          have hz : S_1d.indicator
              (fun φ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q φ)) (Φ c₀) = 0 :=
            Set.indicator_of_notMem hc₀ _
          exact (Finset.prod_eq_zero (Finset.mem_univ c₀) hz).symm
    refine (integral_congr_ae (Eventually.of_forall hind_prod)).trans ?_
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun (_c : Fin d_G) (φ : I → ℝ) ↦
        S_1d.indicator (fun ψ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q ψ)) φ)]
    exact Finset.prod_congr rfl fun _ _ ↦ MeasureTheory.integral_indicator hS1d_meas
  obtain ⟨h1d_lb, _⟩ := gaussian_multidim_smallCube_ratio_ge Q hQ_herm
    (mul_pos hβ hc_pos) hrcube_pos hcoerc_Q
  have hcard_I : 2 * (Fintype.card I : ℝ) = 98 * (Fintype.card (Site4D Nc) : ℝ) := by
    have hc49 : Fintype.card CellNonTreeIdx = 49 := card_cellNonTreeIdx.1
    have hp : Fintype.card I = Fintype.card (Site4D Nc) * 49 := by
      dsimp [I]; rw [Fintype.card_prod, hc49]
    rw [hp]; push_cast; ring
  rw [hcard_I, hrcube_sq] at h1d_lb
  let α_lo : ℝ := max 0 (1 - 98 * (Fintype.card (Site4D Nc) : ℝ) *
    Real.exp (-(1 / 2 : ℝ) * (β * sharpNonTreeCoercivityConst a₀) *
      (r_fluct ^ 2 / ((d_G : ℝ) + 1))))
  have h1d_max : α_lo * multidimGaussZ Q ≤
      ∫ φ in S_1d, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q φ) := by
    dsimp [α_lo]
    rw [max_mul_of_nonneg _ _ hZ_pos.le, zero_mul]
    exact max_le (setIntegral_nonneg hS1d_meas fun _ _ ↦ (Real.exp_pos _).le) h1d_lb
  have hprod_lb : α_lo ^ d_G * (multidimGaussZ Q) ^ d_G ≤ ∫ ξ in S_inscr, g_fluct ξ := by
    rw [hinscr_eq_prod]
    calc α_lo ^ d_G * (multidimGaussZ Q) ^ d_G
        = ∏ _c : Fin d_G, (α_lo * multidimGaussZ Q) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ _c : Fin d_G, ∫ φ in S_1d, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q φ) :=
          Finset.prod_le_prod₀
            (fun _ _ ↦ mul_nonneg (le_max_left 0 _) hZ_pos.le)
            (fun _ _ ↦ h1d_max)
  refine ⟨?_, hub⟩
  have hball_eq : (∫ ξ in S_ball,
        Real.exp (-(β / 2) * (matrixQuadForm (schurCoarseMat Nc a₀) B +
          matrixQuadForm (nonTreeHessMat Nc a₀) (fun i ↦ chartToFaithfulLie F (ξ i))))) =
      C_B * ∫ ξ in S_ball, g_fluct ξ := by
    simp_rw [hsplit_B]; exact MeasureTheory.integral_const_mul C_B _
  rw [hball_eq]
  have hm := mul_le_mul_of_nonneg_left (hprod_lb.trans hinscr_le_ball) hCB_pos.le
  linarith [show C_B * (α_lo ^ d_G * (multidimGaussZ Q) ^ d_G) =
    α_lo ^ d_G * ((multidimGaussZ Q) ^ d_G * C_B) by ring]

/-- **`FCSI3b` (`faithful_curved_saddle_integral_two_sided_sandwich`):**
    Welds `FCBM3b` (`multiplicative_saddle_action_cubic_sandwich`), `FCSI2a`–`FCSI2e`
    (`faithfulNonTreeSaddlePullback`, `faithful_stapledLinkKer_reciprocal_laplace_bounds`),
    `haarExpJacobian` bounds, and `FCSI3a` (`faithful_multicomp_schur_gaussian_pushforward`) into
    explicit two-sided curved compact-group `nonTreeHaar4D G Nc Nf` saddle-ball integral bounds
    around every small coarse configuration `v ℓ = expElemFaithful F (B ℓ).1 (B ℓ).2` on arbitrary
    `F : FaithfulGaugeCarrier G d` (`Spin(4k)` included). -/
theorem faithful_curved_saddle_integral_two_sided_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ β : ℝ} (ha₀ : 0 < a₀) (hβ : 0 < β) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let d_G := lieDimSubgroup H hCl
    let E := EuclideanSpace ℝ (Fin d_G)
    ∃ r_saddle : ℝ, 0 < r_saddle ∧
      r_saddle ≤ min (1 / 80 : ℝ) (haarChartRadius H hCl) ∧
      ∀ {r_c r_fluct : ℝ}, 0 ≤ r_c → 0 < r_fluct →
        sharpSchurSaddleSupConst a₀ * r_c + r_fluct ≤ r_saddle →
        ∀ (B : Link4D Nc → F.lieAlg), (∀ ℓ : Link4D Nc, frobNorm (B ℓ).1 ≤ r_c) →
          let M_tot := sharpSchurSaddleSupConst a₀ * r_c + r_fluct
          let r_w := 240 * M_tot
          let X_sad := treeZeroLieEmbed F hNf (lieSchurSaddle F Nc a₀ B)
          let W_sad : NonTreeLink4D Nc Nf → G :=
            fun w ↦ expElemFaithful F (X_sad w.1).1 (X_sad w.1).2
          let v : Link4D Nc → G := fun ℓ ↦ expElemFaithful F (B ℓ).1 (B ℓ).2
          let I_wire : ℝ := ∫ u in Metric.ball (0 : E) r_w,
            Real.exp (-(β * a₀ / 2) * ‖u‖ ^ 2) ∂volume
          let Z_wire_lo : ℝ := haarChartConst H hCl * (1 / 2 : ℝ) ^ d_G *
            Real.exp (-20 * (β * a₀) * r_w ^ 3) * I_wire
          let Z_wire_hi : ℝ := haarChartConst H hCl *
            Real.exp (20 * (β * a₀) * r_w ^ 3) * I_wire +
              Real.exp (-(β * a₀ / 40) * r_w ^ 2)
          let C_cub : ℝ := β * (15360 + 120000 * a₀) *
            (Fintype.card (Site4D Nc) : ℝ) * M_tot ^ 3
          let α_trunc : ℝ := max 0 (1 - 98 * (Fintype.card (Site4D Nc) : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * (β * sharpNonTreeCoercivityConst a₀) *
              (r_fluct ^ 2 / ((d_G : ℝ) + 1))))
          let G_schur : ℝ := (multidimGaussZ (β • nonTreeHessMat Nc a₀)) ^ d_G *
            Real.exp (-(β / 2) * matrixQuadForm (schurCoarseMat Nc a₀) B)
          let S_ball : Set (NonTreeLink4D Nc Nf → G) :=
            { W | ∀ w : NonTreeLink4D Nc Nf,
                faithfulOnto F ((W_sad w)⁻¹ * W w) ∈ expBall H hCl r_fluct }
          let K_curv : (NonTreeLink4D Nc Nf → G) → ℝ := fun W ↦
            stapledBlockKer G F.wilsonPlaq (β * a₀) (extendTreeOne W) v *
              Real.exp (-β * ∑ p : Plaquette4D Nf,
                ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
          0 < Z_wire_lo ∧
          (haarChartConst H hCl * (1 / 2 : ℝ) ^ d_G) ^
              (Fintype.card (NonTreeLink4D Nc Nf)) *
            (Z_wire_hi⁻¹) ^ (Fintype.card (Link4D Nc)) *
            Real.exp (-C_cub) * α_trunc ^ d_G * G_schur ≤
            (∫ W in S_ball, K_curv W ∂(nonTreeHaar4D G Nc Nf)) ∧
          (∫ W in S_ball, K_curv W ∂(nonTreeHaar4D G Nc Nf)) ≤
            (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
              (Z_wire_lo⁻¹) ^ (Fintype.card (Link4D Nc)) *
              Real.exp C_cub * G_schur := by
  intro H hCl d_G E
  obtain ⟨r_ext, hrext_pos, hrext_chart, hrext_floor⟩ := faithful_exterior_expBall_quadratic_floor F
  let r_saddle : ℝ := min (1 / 2400 : ℝ) (r_ext / 240)
  have hrsad_pos : 0 < r_saddle := lt_min (by norm_num) (div_pos hrext_pos (by norm_num))
  have hrsad_80 : r_saddle ≤ 1 / 80 := (min_le_left _ _).trans (by norm_num)
  have hrsad_chart : r_saddle ≤ haarChartRadius H hCl := by
    have h1 : r_saddle ≤ r_ext / 240 := min_le_right _ _
    linarith
  refine ⟨r_saddle, hrsad_pos, le_min hrsad_80 hrsad_chart, ?_⟩
  intro r_c r_fluct hrc hrf hM_sad B hB M_tot r_w X_sad W_sad v I_wire Z_wire_lo Z_wire_hi C_cub
    α_trunc G_schur S_ball K_curv
  have hc_pos : 0 < sharpNonTreeCoercivityConst a₀ := lt_min (by norm_num) (by linarith)
  have hsup_nn : 0 ≤ sharpSchurSaddleSupConst a₀ := by
    unfold sharpSchurSaddleSupConst
    positivity [hc_pos, sharpNonTreeCTRate_pos ha₀]
  have hM_pos : 0 < M_tot := by dsimp [M_tot]; nlinarith
  have hM_80 : M_tot ≤ 1 / 80 := hM_sad.trans hrsad_80
  have hM_2400 : M_tot ≤ 1 / 2400 := hM_sad.trans (min_le_left _ _)
  have hrf_le_M : r_fluct ≤ M_tot := by dsimp [M_tot]; nlinarith
  have hrf_chart : r_fluct ≤ haarChartRadius H hCl := hrf_le_M.trans (hM_sad.trans hrsad_chart)
  have hrw_pos : 0 < r_w := by dsimp [r_w]; positivity
  have hrw_rext : r_w ≤ r_ext := by
    have h1 : M_tot ≤ r_ext / 240 := hM_sad.trans (min_le_right _ _)
    dsimp [r_w]; linarith
  have hrw_chart : r_w ≤ haarChartRadius H hCl := hrw_rext.trans hrext_chart
  have hβa_pos : 0 < β * a₀ := mul_pos hβ ha₀
  -- Positivity of `I_wire` and `Z_wire_lo`.
  have hIwire_pos : 0 < I_wire := by
    dsimp [I_wire]
    let B_half := Metric.closedBall (0 : E) (r_w / 2)
    have hsub : B_half ⊆ Metric.ball (0 : E) r_w :=
      Metric.closedBall_subset_ball (by linarith)
    have hint_b : IntegrableOn (fun u : E ↦ Real.exp (-(β * a₀ / 2) * ‖u‖ ^ 2))
        (Metric.ball (0 : E) r_w) volume := by
      have : IsFiniteMeasure ((volume : Measure E).restrict (Metric.ball (0 : E) r_w)) := ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact measure_ball_lt_top⟩
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg ‖u‖))
    let c_min : ℝ := Real.exp (-(β * a₀ / 2) * (r_w / 2) ^ 2)
    have hcmin_pos : 0 < c_min := Real.exp_pos _
    have hvol_pos : 0 < volume.real B_half := by
      have hopen_sub : Metric.ball (0 : E) (r_w / 2) ⊆ B_half := Metric.ball_subset_closedBall
      have hm_pos : 0 < volume (Metric.ball (0 : E) (r_w / 2)) :=
        Metric.measure_ball_pos volume 0 (by linarith)
      have hm_lt : volume B_half < ⊤ := measure_closedBall_lt_top
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hm_pos.trans_le (measure_mono hopen_sub)).ne' hm_lt.ne
    calc 0 < volume.real B_half * c_min := mul_pos hvol_pos hcmin_pos
      _ = ∫ _u in B_half, c_min ∂volume := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ u in B_half, Real.exp (-(β * a₀ / 2) * ‖u‖ ^ 2) ∂volume := by
          have : IsFiniteMeasure (volume.restrict B_half) := ⟨by
            rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
            exact measure_closedBall_lt_top⟩
          refine setIntegral_mono_on (integrable_const c_min) (hint_b.mono_set hsub)
            Metric.isClosed_closedBall.measurableSet fun u hu ↦ ?_
          rw [Metric.mem_closedBall, dist_zero_right] at hu
          have hsq := pow_le_pow_left₀ (norm_nonneg u) hu 2
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left hsq (by linarith))
      _ ≤ ∫ u in Metric.ball (0 : E) r_w, Real.exp (-(β * a₀ / 2) * ‖u‖ ^ 2) ∂volume :=
          setIntegral_mono_set hint_b (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            hsub.eventuallyLE
  have hZwlo_pos : 0 < Z_wire_lo := by
    dsimp [Z_wire_lo]
    positivity [haarChartConst_pos H hCl]
  have hZwhi_pos : 0 < Z_wire_hi := by
    dsimp [Z_wire_hi]
    positivity [haarChartConst_pos H hCl]
  -- Continuity of `K_curv` and saddle pullback via `FCSI2b`.
  have hcont_ext1 : Continuous (extendTreeOne : (NonTreeLink4D Nc Nf → G) → (Link4D Nf → G)) := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simpa only [extendTreeOne, dite_eq_left_of_eq_true (eq_true he)] using
        (continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf) :
          Continuous fun W : NonTreeLink4D Nc Nf → G ↦ W ⟨e, he⟩)
    · simpa only [extendTreeOne, dite_eq_right_of_eq_false (eq_false he)] using continuous_const
  have hK_cont : Continuous K_curv := by
    dsimp [K_curv]
    refine ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc)
        F.continuous_wilsonPlaq (β * a₀) v).comp hcont_ext1).mul ?_
    refine Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ continuous_const.sub
        (F.continuous_wilsonPlaq.comp ?_)))
    let y := p.1; let μ := p.2.1.1; let ν := p.2.1.2
    exact ((((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
      (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv).comp
      hcont_ext1
  have hpull := faithfulNonTreeSaddlePullback F hNf W_sad hK_cont hrf hrf_chart
  dsimp only [H, hCl, E, S_ball] at hpull ⊢
  rw [hpull]
  let I := Site4D Nc × CellNonTreeIdx
  let B_fluct : Set (I → E) := { ξ : I → E | ∀ i : I, ‖ξ i‖ < r_fluct }
  have hBf_meas : MeasurableSet B_fluct := by
    have heq : B_fluct = Set.univ.pi (fun _ : I ↦ Metric.ball (0 : E) r_fluct) := by
      ext ξ; simp only [B_fluct, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball,
        dist_zero_right]
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  -- Pointwise bounds on `K_curv(...) * ∏ i, jacEucl H hCl (ξ i)` for `ξ ∈ B_fluct`.
  obtain ⟨hZd_pos, _, hgauss_trunc⟩ :=
    faithful_multicomp_schur_gaussian_pushforward F ha₀ hβ B
  obtain ⟨hg_lb, hg_ub⟩ := hgauss_trunc hrf
  let g_gauss : (I → E) → ℝ := fun ξ ↦
    Real.exp (-(β / 2) * (matrixQuadForm (schurCoarseMat Nc a₀) B +
      matrixQuadForm (nonTreeHessMat Nc a₀) (fun i ↦ chartToFaithfulLie F (ξ i))))
  have hint_gg : IntegrableOn g_gauss B_fluct volume := by
    have : IsFiniteMeasure ((volume : Measure (I → E)).restrict B_fluct) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      have heq : B_fluct = Set.univ.pi (fun _ : I ↦ Metric.ball (0 : E) r_fluct) := by
        ext ξ; simp only [B_fluct, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball,
          dist_zero_right]
      rw [heq]
      change (Measure.pi fun _ : I ↦ (volume : Measure E))
        (Set.univ.pi fun _ : I ↦ Metric.ball (0 : E) r_fluct) < ⊤
      rw [Measure.pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ measure_ball_lt_top⟩
    have hc_gg : Continuous g_gauss := by
      dsimp [g_gauss]
      refine Real.continuous_exp.comp (continuous_const.mul (continuous_const.add ?_))
      have h1 : (fun ξ : I → E ↦ matrixQuadForm (nonTreeHessMat Nc a₀)
            (fun i ↦ chartToFaithfulLie F (ξ i))) =
          fun ξ ↦ ∑ c : Fin d_G, quadFormMat (nonTreeHessMat Nc a₀) (fun i ↦ (ξ i).ofLp c) :=
        funext fun ξ ↦ matrixQuadForm_chartToFaithfulLie_eq_sum_fcsi F (nonTreeHessMat Nc a₀) ξ
      rw [h1]
      refine continuous_finsetSum _ fun c _ ↦ ?_
      unfold quadFormMat
      exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (((EuclideanSpace.proj c).continuous.comp (continuous_apply i)).mul continuous_const).mul
          ((EuclideanSpace.proj c).continuous.comp (continuous_apply j))
    refine Integrable.mono' (integrable_const (1 : ℝ)) hc_gg.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnn_h : 0 ≤ matrixQuadForm (nonTreeHessMat Nc a₀)
        (fun i ↦ chartToFaithfulLie F (ξ i)) := by
      have hc := (lieSchurSaddle_frobNorm_and_square_completion F hNf ha₀ hrc hB).2.2.1
        (fun i ↦ chartToFaithfulLie F (ξ i))
      have hsum_nn : 0 ≤ sharpNonTreeCoercivityConst a₀ *
          ∑ i, frobNorm (chartToFaithfulLie F (ξ i)).1 ^ 2 :=
        mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [hc.1]
    have hnn_s : 0 ≤ matrixQuadForm (schurCoarseMat Nc a₀) B :=
      (lieSchurSaddle_frobNorm_and_square_completion F hNf ha₀ hrc hB).2.2.2.1
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (add_nonneg hnn_s hnn_h))
  let f_pull : (I → E) → ℝ := fun ξ ↦
    K_curv (fun w ↦ W_sad w *
      (faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
      (∏ i : I, jacEucl H hCl (ξ i))
  have hf_cont : Continuous f_pull := by
    dsimp only [f_pull, E, d_G]
    refine (hK_cont.comp (continuous_pi fun w ↦ continuous_const.mul
      ((faithfulHomeomorph F).symm.continuous.comp
        ((continuous_expEucl H hCl).comp
          (continuous_apply ((nonTreeCellEquiv hNf).symm w)))))).mul
      (continuous_finsetProd _ fun i _ ↦
        (continuous_jacEucl H hCl).comp
          (continuous_apply i :
            Continuous fun ξ : I → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) ↦ ξ i))
  have hint_fp : IntegrableOn f_pull B_fluct volume := by
    let B_closed : Set (I → E) := Set.univ.pi (fun _ : I ↦ Metric.closedBall (0 : E) r_fluct)
    have hcomp_c : IsCompact B_closed := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 r_fluct
    have hsub_c : B_fluct ⊆ B_closed := fun ξ hξ i _ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hξ i).le
    exact (hf_cont.continuousOn.integrableOn_compact hcomp_c).mono_set hsub_c
  have hcard_nt : Fintype.card (NonTreeLink4D Nc Nf) = Fintype.card I :=
    (Fintype.card_congr (nonTreeCellEquiv hNf)).symm
  obtain ⟨hsad_bd, _, _, _⟩ := lieSchurSaddle_frobNorm_and_square_completion F hNf ha₀ hrc hB
  -- Pointwise lower and upper bounds on `f_pull ξ` for `ξ ∈ B_fluct`.
  have hpt_bounds : ∀ ξ ∈ B_fluct,
      ((1 / 2 : ℝ) ^ d_G) ^ (Fintype.card I) *
        (Z_wire_hi⁻¹) ^ (Fintype.card (Link4D Nc)) * Real.exp (-C_cub) * g_gauss ξ ≤ f_pull ξ ∧
      f_pull ξ ≤
        (Z_wire_lo⁻¹) ^ (Fintype.card (Link4D Nc)) * Real.exp C_cub * g_gauss ξ := by
    intro ξ hξ
    let φ : I → F.lieAlg := fun i ↦ chartToFaithfulLie F (ξ i)
    have hφ_bd : ∀ i : I, frobNorm (φ i).1 ≤ r_fluct := fun i ↦ by
      dsimp [φ]; rw [frobNorm_chartToFaithfulLie_fcsi]; exact (hξ i).le
    let Y := treeZeroLieEmbed F hNf φ
    let Z := treeZeroLieEmbed F hNf (lieSchurSaddle F Nc a₀ B + φ)
    let W_mult : NonTreeLink4D Nc Nf → G := fun w ↦ W_sad w *
      (faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))
    let U_mult : Link4D Nf → G := fun e ↦
      expElemFaithful F (X_sad e).1 (X_sad e).2 * expElemFaithful F (Y e).1 (Y e).2
    have hexp0_fcsi : expElemFaithful F (0 : F.lieAlg).1 (0 : F.lieAlg).2 = 1 := by
      apply F.faithful
      rw [rep_expElemFaithful, F.rep.ρ_one, Submodule.coe_zero]
      exact NormedSpace.exp_zero
    have hU_eq : extendTreeOne W_mult = U_mult := by
      funext e
      unfold extendTreeOne U_mult
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left_of_eq_true (eq_true he)]
        have hW_eq : W_sad ⟨e, he⟩ = expElemFaithful F (X_sad e).1 (X_sad e).2 := rfl
        have hY_eq : Y e = chartToFaithfulLie F (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)) := by
          unfold Y treeZeroLieEmbed extendTreeZero
          rw [dite_eq_left_of_eq_true (eq_true he)]
          rfl
        dsimp only [W_mult]
        rw [hW_eq, hY_eq]
        exact congrArg (expElemFaithful F (X_sad e).1 (X_sad e).2 * ·)
          (faithfulHomeomorph_symm_expEucl_eq_expElemFaithful F
            (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)))
      · rw [dite_eq_right_of_eq_false (eq_false he)]
        have hX0 : X_sad e = 0 := by
          unfold X_sad treeZeroLieEmbed extendTreeZero
          rw [dite_eq_right_of_eq_false (eq_false he)]
        have hY0 : Y e = 0 := by
          unfold Y treeZeroLieEmbed extendTreeZero
          rw [dite_eq_right_of_eq_false (eq_false he)]
        rw [hX0, hY0, hexp0_fcsi, mul_one]
    -- Linearization bounds on `U_mult` with `2 * M_tot` for `FCSI2e`.
    have hX_bd : ∀ e : Link4D Nf, frobNorm (X_sad e).1 ≤ sharpSchurSaddleSupConst a₀ * r_c := by
      intro e
      unfold X_sad treeZeroLieEmbed extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left_of_eq_true (eq_true he)]; exact hsad_bd _
      · rw [dite_eq_right_of_eq_false (eq_false he), Submodule.coe_zero, frobNorm_zero]
        exact mul_nonneg hsup_nn hrc
    have hY_bd : ∀ e : Link4D Nf, frobNorm (Y e).1 ≤ r_fluct := by
      intro e
      unfold Y treeZeroLieEmbed extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left_of_eq_true (eq_true he)]; exact hφ_bd _
      · rw [dite_eq_right_of_eq_false (eq_false he), Submodule.coe_zero, frobNorm_zero]
        exact hrf.le
    have hZ_eq_sum : ∀ e : Link4D Nf, (Z e).1 = (X_sad e).1 + (Y e).1 := by
      intro e
      unfold Z X_sad Y treeZeroLieEmbed extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left_of_eq_true (eq_true he), dite_eq_left_of_eq_true (eq_true he),
          dite_eq_left_of_eq_true (eq_true he)]
        rfl
      · rw [dite_eq_right_of_eq_false (eq_false he), dite_eq_right_of_eq_false (eq_false he),
          dite_eq_right_of_eq_false (eq_false he), Submodule.coe_zero, zero_add]
    have hZ_bd2 : ∀ e : Link4D Nf, frobNorm (Z e).1 ≤ 2 * M_tot := fun e ↦ by
      rw [hZ_eq_sum e]
      have ht := frobNorm_add_le (X_sad e).1 (Y e).1
      have hx := hX_bd e; have hy := hY_bd e
      dsimp [M_tot]; linarith
    have hU_lin2 : ∀ e : Link4D Nf,
        frobNorm (F.rep.ρ (U_mult e) - 1 - (Z e).1) ≤ 2 * (2 * M_tot) ^ 2 ∧
          frobNorm (F.rep.ρ (U_mult e) - 1) ≤ 2 * (2 * M_tot) := fun e ↦ by
      obtain ⟨hex, hrx⟩ := single_exp_lin_fcsi hM_pos.le (by linarith)
        ((hX_bd e).trans (by dsimp [M_tot]; linarith))
      obtain ⟨hey, hry⟩ := single_exp_lin_fcsi hM_pos.le (by linarith)
        ((hY_bd e).trans hrf_le_M)
      have hex' : frobNorm ((repToUnitaryHom F.rep
          (expElemFaithful F (X_sad e).1 (X_sad e).2)).1 - 1 - (X_sad e).1) ≤ 2 * M_tot ^ 2 := by
        change frobNorm (F.rep.ρ _ - 1 - _) ≤ _; rw [rep_expElemFaithful]; exact hex
      have hey' : frobNorm ((repToUnitaryHom F.rep
          (expElemFaithful F (Y e).1 (Y e).2)).1 - 1 - (Y e).1) ≤ 2 * M_tot ^ 2 := by
        change frobNorm (F.rep.ρ _ - 1 - _) ≤ _; rw [rep_expElemFaithful]; exact hey
      have hrx' : frobNorm ((repToUnitaryHom F.rep
          (expElemFaithful F (X_sad e).1 (X_sad e).2)).1 - 1) ≤ 2 * M_tot := by
        change frobNorm (F.rep.ρ _ - 1) ≤ _; rw [rep_expElemFaithful]; exact hrx
      have hry' : frobNorm ((repToUnitaryHom F.rep
          (expElemFaithful F (Y e).1 (Y e).2)).1 - 1) ≤ 2 * M_tot := by
        change frobNorm (F.rep.ρ _ - 1) ≤ _; rw [rep_expElemFaithful]; exact hry
      obtain ⟨he_xy, hr_xy⟩ := unitary_mul_lin_fcsi
        (repToUnitaryHom F.rep (expElemFaithful F (X_sad e).1 (X_sad e).2))
        (repToUnitaryHom F.rep (expElemFaithful F (Y e).1 (Y e).2))
        (X_sad e).1 (Y e).1 (by positivity : 0 ≤ 2 * M_tot)
        hex' hey' hrx' hry' ((hY_bd e).trans hrf_le_M)
      have hhom : (repToUnitaryHom F.rep (expElemFaithful F (X_sad e).1 (X_sad e).2) *
          repToUnitaryHom F.rep (expElemFaithful F (Y e).1 (Y e).2)).1 = F.rep.ρ (U_mult e) := by
        dsimp [U_mult]; rw [F.rep.ρ_mul]; rfl
      rw [hhom, ← hZ_eq_sum e] at he_xy
      rw [hhom] at hr_xy
      have hr6 : 2 * M_tot ^ 2 + 2 * M_tot ^ 2 + 2 * M_tot * M_tot = 6 * M_tot ^ 2 := by ring
      have hr8 : 2 * (2 * M_tot) ^ 2 = 8 * M_tot ^ 2 := by ring
      exact ⟨he_xy.trans (by linarith [sq_nonneg M_tot]), hr_xy.trans (by linarith)⟩
    let v_avg : Link4D Nc → G := fun ℓ ↦
      expElemFaithful F (linStapledAvg (fun e ↦ (Z e).1) ℓ)
        (linStapledAvg_mem_lieAlg_fcbm F Z ℓ)
    have hwire_each : ∀ ℓ : Link4D Nc,
        Z_wire_hi⁻¹ ≤ stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v_avg ℓ) ∧
          stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v_avg ℓ) ≤ Z_wire_lo⁻¹ := fun ℓ ↦ by
      have hrec := faithful_stapledLinkKer_reciprocal_laplace_bounds F hβa_pos
        (by positivity : 0 ≤ 2 * M_tot) hrw_pos hrw_chart
        (by dsimp [r_w]; linarith)
        (fun g hg ↦ hrext_floor hrw_pos hrw_rext g hg)
        (fun e ↦ (hU_lin2 e).1) (fun e ↦ (hU_lin2 e).2) hZ_bd2 ℓ
      have hk_pos : 0 < stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v_avg ℓ) :=
        (stapledLinkKer_reciprocal_probHaar_eq G F.continuous_wilsonPlaq (β * a₀) U_mult ℓ
          (v_avg ℓ)).1
      refine ⟨?_, ?_⟩
      · rw [inv_le_comm₀ hZwhi_pos hk_pos]; exact hrec.2
      · rw [le_inv_comm₀ hk_pos hZwlo_pos]; exact hrec.1
    have hwire_prod :
        (Z_wire_hi⁻¹) ^ (Fintype.card (Link4D Nc)) ≤
          (∏ ℓ : Link4D Nc, stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v_avg ℓ)) ∧
        (∏ ℓ : Link4D Nc, stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v_avg ℓ)) ≤
          (Z_wire_lo⁻¹) ^ (Fintype.card (Link4D Nc)) := by
      refine ⟨?_, ?_⟩
      · calc (Z_wire_hi⁻¹) ^ (Fintype.card (Link4D Nc))
            = ∏ _ℓ : Link4D Nc, Z_wire_hi⁻¹ := by rw [Finset.prod_const, Finset.card_univ]
          _ ≤ ∏ ℓ : Link4D Nc, stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v_avg ℓ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr hZwhi_pos.le)
                (fun ℓ _ ↦ (hwire_each ℓ).1)
      · calc (∏ ℓ : Link4D Nc, stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v_avg ℓ))
            ≤ ∏ _ℓ : Link4D Nc, Z_wire_lo⁻¹ :=
              Finset.prod_le_prod₀
                (fun ℓ _ ↦ (inv_nonneg.mpr hZwhi_pos.le).trans (hwire_each ℓ).1)
                (fun ℓ _ ↦ (hwire_each ℓ).2)
          _ = (Z_wire_lo⁻¹) ^ (Fintype.card (Link4D Nc)) := by
              rw [Finset.prod_const, Finset.card_univ]
    -- Ratio identity + `FCBM3b` cubic sandwich.
    have hsand := multiplicative_saddle_action_cubic_sandwich F hNf ha₀ hrc hrf.le hB hφ_bd hM_80
    have hker_split : K_curv W_mult =
        (∏ ℓ : Link4D Nc, stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v_avg ℓ)) *
          Real.exp (-β * ((∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_mult p))) +
            ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer G F.wilsonPlaq a₀ U_mult ℓ (v_avg ℓ) /
              stapledLinkKer G F.wilsonPlaq a₀ U_mult ℓ (v ℓ)))) := by
      dsimp [K_curv]
      rw [hU_eq]
      unfold stapledBlockKer
      have hrat_each : ∀ ℓ : Link4D Nc,
          stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v ℓ) =
            stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v_avg ℓ) *
              Real.exp (-β * Real.log (stapledLinkKer G F.wilsonPlaq a₀ U_mult ℓ (v_avg ℓ) /
                stapledLinkKer G F.wilsonPlaq a₀ U_mult ℓ (v ℓ))) := fun ℓ ↦ by
        have hn1 : 0 < stapledLinkNorm G F.wilsonPlaq (β * a₀) U_mult ℓ :=
          stapledLinkNorm_pos G F.continuous_wilsonPlaq (β * a₀) U_mult ℓ
        have hn0 : 0 < stapledLinkNorm G F.wilsonPlaq a₀ U_mult ℓ :=
          stapledLinkNorm_pos G F.continuous_wilsonPlaq a₀ U_mult ℓ
        have hact_scale : ∀ u : G,
            stapledLinkAct F.wilsonPlaq (β * a₀) U_mult ℓ u =
              β * stapledLinkAct F.wilsonPlaq a₀ U_mult ℓ u := fun u ↦ by
          rw [stapledLinkAct_def, stapledLinkAct_def]; ring
        have hlog_a0 : Real.log (stapledLinkKer G F.wilsonPlaq a₀ U_mult ℓ (v_avg ℓ) /
            stapledLinkKer G F.wilsonPlaq a₀ U_mult ℓ (v ℓ)) =
            stapledLinkAct F.wilsonPlaq a₀ U_mult ℓ (v_avg ℓ) -
              stapledLinkAct F.wilsonPlaq a₀ U_mult ℓ (v ℓ) := by
          unfold stapledLinkKer
          rw [div_div_div_cancel_right₀ hn0.ne', ← Real.exp_sub, Real.log_exp]
        rw [hlog_a0]
        unfold stapledLinkKer
        rw [hact_scale (v ℓ), hact_scale (v_avg ℓ), div_mul_eq_mul_div, ← Real.exp_add]
        congr 2; ring
      simp_rw [hrat_each]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hexp_sand :
        Real.exp (-C_cub) * g_gauss ξ ≤
          Real.exp (-β * ((∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_mult p))) +
            ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer G F.wilsonPlaq a₀ U_mult ℓ (v_avg ℓ) /
              stapledLinkKer G F.wilsonPlaq a₀ U_mult ℓ (v ℓ)))) ∧
        Real.exp (-β * ((∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_mult p))) +
            ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer G F.wilsonPlaq a₀ U_mult ℓ (v_avg ℓ) /
              stapledLinkKer G F.wilsonPlaq a₀ U_mult ℓ (v ℓ)))) ≤
          Real.exp C_cub * g_gauss ξ := by
      obtain ⟨hl_s, hu_s⟩ := abs_le.mp hsand
      have hm_l := mul_le_mul_of_nonneg_left hl_s hβ.le
      have hm_u := mul_le_mul_of_nonneg_left hu_s hβ.le
      dsimp [g_gauss, C_cub, M_tot]
      rw [← Real.exp_add, ← Real.exp_add]
      exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
    have hjac_bds :
        ((1 / 2 : ℝ) ^ d_G) ^ (Fintype.card I) ≤ (∏ i : I, jacEucl H hCl (ξ i)) ∧
          (∏ i : I, jacEucl H hCl (ξ i)) ≤ 1 := by
      refine ⟨?_, ?_⟩
      · calc ((1 / 2 : ℝ) ^ d_G) ^ (Fintype.card I)
            = ∏ _i : I, ((1 / 2 : ℝ) ^ d_G) := by rw [Finset.prod_const, Finset.card_univ]
          _ ≤ ∏ i : I, jacEucl H hCl (ξ i) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
                unfold jacEucl
                refine inv_two_pow_le_haarExpJacobian ?_
                rw [frobNorm_chartToLie]
                exact (hξ i).le.trans (hrf_le_M.trans (by linarith))
      · calc (∏ i : I, jacEucl H hCl (ξ i))
            ≤ ∏ _i : I, (1 : ℝ) :=
              Finset.prod_le_prod₀
                (fun i _ ↦ (haarExpJacobian_pos (by
                  rw [frobNorm_chartToLie]
                  exact (hξ i).le.trans (hrf_le_M.trans (by linarith)))).le)
                (fun i _ ↦ (haarExpJacobian_le_one (by
                  rw [frobNorm_chartToLie]
                  exact (hξ i).le.trans (hrf_le_M.trans (by linarith)))).2)
          _ = 1 := Finset.prod_const_one
    have hf_val : f_pull ξ = K_curv W_mult * (∏ i : I, jacEucl H hCl (ξ i)) := rfl
    rw [hf_val, hker_split]
    have hprod_nn :
        0 ≤ ∏ ℓ : Link4D Nc, stapledLinkKer G F.wilsonPlaq (β * a₀) U_mult ℓ (v_avg ℓ) :=
      (pow_nonneg (inv_nonneg.mpr hZwhi_pos.le) _).trans hwire_prod.1
    have hjac_nn : 0 ≤ ∏ i : I, jacEucl H hCl (ξ i) :=
      (pow_nonneg (by positivity) _).trans hjac_bds.1
    refine ⟨?_, ?_⟩
    · have hm1 := mul_le_mul hwire_prod.1 hexp_sand.1 (by positivity) hprod_nn
      have hm2 := mul_le_mul hm1 hjac_bds.1 (by positivity)
        (mul_nonneg hprod_nn (Real.exp_pos _).le)
      linarith [show ((Z_wire_hi⁻¹) ^ (Fintype.card (Link4D Nc)) *
            (Real.exp (-C_cub) * g_gauss ξ)) *
          ((1 / 2 : ℝ) ^ d_G) ^ (Fintype.card I) =
        ((1 / 2 : ℝ) ^ d_G) ^ (Fintype.card I) *
          (Z_wire_hi⁻¹) ^ (Fintype.card (Link4D Nc)) * Real.exp (-C_cub) * g_gauss ξ by ring]
    · have hm1 := mul_le_mul hwire_prod.2 hexp_sand.2 (Real.exp_pos _).le
        (pow_nonneg (inv_nonneg.mpr hZwlo_pos.le) _)
      have hm2 := mul_le_mul hm1 hjac_bds.2 hjac_nn (by positivity)
      linarith
  -- Integrate `hpt_bounds` over `B_fluct` and scale by `(haarChartConst H hCl) ^ |NonTreeLink4D|`.
  refine ⟨hZwlo_pos, ?_, ?_⟩
  · have hint_lo := setIntegral_mono_on (hint_gg.const_mul _) hint_fp hBf_meas
      fun ξ hξ ↦ (hpt_bounds ξ hξ).1
    rw [MeasureTheory.integral_const_mul] at hint_lo
    have h1 := mul_le_mul_of_nonneg_left hg_lb
      (show 0 ≤ ((1 / 2 : ℝ) ^ d_G) ^ (Fintype.card I) *
          (Z_wire_hi⁻¹) ^ (Fintype.card (Link4D Nc)) * Real.exp (-C_cub) by positivity)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hint_lo)
      (pow_nonneg (haarChartConst_pos H hCl).le (Fintype.card (NonTreeLink4D Nc Nf)))
    have hpow_merge :
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
          (((1 / 2 : ℝ) ^ d_G) ^ (Fintype.card I) *
            (Z_wire_hi⁻¹) ^ (Fintype.card (Link4D Nc)) * Real.exp (-C_cub) *
              (α_trunc ^ d_G * G_schur)) =
        (haarChartConst H hCl * (1 / 2 : ℝ) ^ d_G) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
          (Z_wire_hi⁻¹) ^ (Fintype.card (Link4D Nc)) *
          Real.exp (-C_cub) * α_trunc ^ d_G * G_schur := by
      rw [← hcard_nt, mul_pow]; ring
    linarith [h2, hpow_merge]
  · have hint_hi := setIntegral_mono_on hint_fp (hint_gg.const_mul _) hBf_meas
      fun ξ hξ ↦ (hpt_bounds ξ hξ).2
    rw [MeasureTheory.integral_const_mul] at hint_hi
    have h1 := mul_le_mul_of_nonneg_left hg_ub
      (show 0 ≤ (Z_wire_lo⁻¹) ^ (Fintype.card (Link4D Nc)) * Real.exp C_cub by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hint_hi.trans h1)
      (pow_nonneg (haarChartConst_pos H hCl).le (Fintype.card (NonTreeLink4D Nc Nf)))
    linarith [h2, show (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        ((Z_wire_lo⁻¹) ^ (Fintype.card (Link4D Nc)) * Real.exp C_cub * G_schur) =
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        (Z_wire_lo⁻¹) ^ (Fintype.card (Link4D Nc)) * Real.exp C_cub * G_schur by ring]

/-! ## Section 4 (`FCSI4`): DAG-Pure General-`B_Φ` Range-`r₀` Coupled `L¹` Exit & Cut-Slab Weld -/

private lemma pos_and_abs_log_one_add_le_two_fcsi {x : ℝ} (hx : |x| ≤ 1 / 2) :
    0 < 1 + x ∧ |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ 1 / 2 := (abs_le.mp hx).2
  have h1x_pos : 0 < 1 + x := by linarith
  refine ⟨h1x_pos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hsub : 1 - 2 * |x| / (1 + 2 * |x|) ≤ 1 + x := by
      have habs : 0 ≤ |x| := abs_nonneg x
      have hden : 0 < 1 + 2 * |x| := by positivity
      rw [sub_le_iff_le_add, ← sub_nonneg]
      have hrew : (1 + x) + 2 * |x| / (1 + 2 * |x|) - 1 =
          (x * (1 + 2 * |x|) + 2 * |x|) / (1 + 2 * |x|) := by field_simp; ring
      rw [hrew]
      refine div_nonneg ?_ hden.le
      rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0]; positivity
      · rw [abs_of_neg h0]; nlinarith
    have hexp : Real.exp (-2 * |x|) ≤ 1 + x := by
      have h1 : Real.exp (-2 * |x|) = (Real.exp (2 * |x|))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      rw [h1]
      have h2 : 1 + 2 * |x| ≤ Real.exp (2 * |x|) := by
        linarith [Real.add_one_le_exp (2 * |x|)]
      have hinv : (Real.exp (2 * |x|))⁻¹ ≤ (1 + 2 * |x|)⁻¹ :=
        inv_anti₀ (by positivity) h2
      have hrew : (1 + 2 * |x|)⁻¹ = 1 - 2 * |x| / (1 + 2 * |x|) := by
        have hd : 1 + 2 * |x| ≠ 0 := by positivity
        field_simp; ring
      exact hinv.trans (by rw [hrew]; exact hsub)
    calc -(2 * |x|) = Real.log (Real.exp (-2 * |x|)) := by rw [Real.log_exp]; ring
      _ ≤ Real.log (1 + x) := Real.log_le_log (Real.exp_pos _) hexp
  · calc Real.log (1 + x) ≤ x := Real.log_le_sub_one_of_pos h1x_pos |>.trans (by linarith)
      _ ≤ |x| := le_abs_self x
      _ ≤ 2 * |x| := by linarith [abs_nonneg x]

/-- **`FCSI4a` (`GeneralRangeCoupledExitTheory`):**
    DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` tokens) coupled `L¹`-dressed
    exit packaging at range `r₀` and patch amplitude ceiling `B_Φ` for arbitrary
    `F : FaithfulGaugeCarrier G d`. -/
structure GeneralRangeCoupledExitTheory
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) (F : FaithfulGaugeCarrier G d) (r₀ : ℕ) (B_Φ : ℝ) (M₀ : ℕ) [NeZero M₀] where
  sideTheory : GradedBridgeReduction4D.SideTheory G
  β_eff : ℝ
  c_rect : ℝ
  Φ_loc : (PatchLinkIdx r₀ → G) → ℝ
  hΦ_cont : Continuous Φ_loc
  hΦ_gi : IsPatchGaugeInvariant Φ_loc
  β_bare : ℝ
  hβ_bare : 0 ≤ β_bare
  sharpnesses : List ℝ
  hsharp_pos : ∀ a ∈ sharpnesses, 0 < a
  hpush : sideTheory =
    GradedBridgeReduction4D.blockAlong G F.continuous_wilsonPlaq sharpnesses
      (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare)
  z_half : ℝ
  hz_half_pos : 0 < z_half
  R_wrap_h : (Link4D (boxHalf4D M₀) → G) → ℝ
  R_wrap_f : (Link4D (boxFull4D M₀) → G) → ℝ
  E_lf_h : (Link4D (boxHalf4D M₀) → G) → ℝ
  E_lf_f : (Link4D (boxFull4D M₀) → G) → ℝ
  hR_h_cont : Continuous R_wrap_h
  hR_f_cont : Continuous R_wrap_f
  hE_h_cont : Continuous E_lf_h
  hE_f_cont : Continuous E_lf_f
  hdensity_half : ∀ U : Link4D (boxHalf4D M₀) → G,
    (sideTheory M₀).half U =
      z_half * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
        (fun U' ↦ localPatchAction4D Φ_loc U' + R_wrap_h U') U + E_lf_h U
  hdensity_full : ∀ V : Link4D (boxFull4D M₀) → G,
    (sideTheory M₀).full V =
      z_half ^ 2 * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
        (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap_f V') V + E_lf_f V

/-- **`FCSI4b` (`InGeneralRangeCoupledExitTube`):**
    DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` tokens) quantitative exit
    tube allowing arbitrary range `2 ≤ r₀` (including `sharpReblockPatchRadius = 417`) and arbitrary
    patch ceiling `0 ≤ B_Φ` (`B_Φ = O(β_exit)` after `m ≥ 1` Schur steps). -/
structure InGeneralRangeCoupledExitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (B_Φ β_lo β_hi C_rect : ℝ) {M₀ : ℕ} [NeZero M₀]
    (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀) : Prop where
  hr₀ : 2 ≤ r₀
  hBΦ_nn : 0 ≤ B_Φ
  hβ_lo : β_lo ≤ T.β_eff
  hβ_hi : T.β_eff ≤ β_hi
  hrect_bd : |T.c_rect| ≤ C_rect
  hΦ_bd : ∀ p : PatchLinkIdx r₀ → G, |T.Φ_loc p| ≤ B_Φ
  hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → G, |T.R_wrap_h U| ≤ 1 / 2560
  hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → G, |T.R_wrap_f V| ≤ 1 / 1280
  hElf_h_l1 : ∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
    (1 / 5120 : ℝ) *
      (T.z_half * dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxHalf4D M₀)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U'))
  hElf_f_l1 : ∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
    (1 / 2560 : ℝ) * (T.z_half ^ 2 *
      dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxFull4D M₀)
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V'))

/-- **`FCSI4c` (`generalRangeCoupledExit_defect_close_to_dressed`):**
    Every `T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀` inside
    `InGeneralRangeCoupledExitTube` satisfies `|theoryDefect G T.sideTheory M₀ -
    dressedSwapDefect4D G F.wilsonPlaq T.β_eff T.c_rect M₀ (localPatchAction4D T.Φ_loc)
    (localPatchAction4D T.Φ_loc)| ≤ 1 / 160`. -/
theorem generalRangeCoupledExit_defect_close_to_dressed
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (B_Φ β_lo β_hi C_rect : ℝ) (M₀ : ℕ) [NeZero M₀]
    (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀)
    (htube : InGeneralRangeCoupledExitTube G F r₀ B_Φ β_lo β_hi C_rect T) :
    |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ -
      dressedSwapDefect4D G F.wilsonPlaq T.β_eff T.c_rect M₀
        (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤ 1 / 160 := by
  let Kh₀ : (Link4D (boxHalf4D M₀) → G) → ℝ :=
    fun U ↦ localPatchAction4D T.Φ_loc U + T.R_wrap_h U
  let Kf₀ : (Link4D (boxFull4D M₀) → G) → ℝ :=
    fun V ↦ localPatchAction4D T.Φ_loc V + T.R_wrap_f V
  have hKh₀_cont : Continuous Kh₀ :=
    (continuous_localPatchAction4D T.hΦ_cont).add T.hR_h_cont
  have hKf₀_cont : Continuous Kf₀ :=
    (continuous_localPatchAction4D T.hΦ_cont).add T.hR_f_cont
  have hBh_cont : Continuous (dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kh₀) :=
    (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq T.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D F.continuous_wilsonPlaq)).add
          hKh₀_cont))
  have hBf_cont : Continuous (dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kf₀) :=
    (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq T.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D F.continuous_wilsonPlaq)).add
          hKf₀_cont))
  set Z_h₀ := dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxHalf4D M₀) Kh₀
  set Z_f₀ := dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxFull4D M₀) Kf₀
  have hZh₀_pos : 0 < Z_h₀ := by
    unfold Z_h₀ dressedPartition4D
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hBh_cont.continuousOn
    calc (0 : ℝ) < dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kh₀ u₀ :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
      _ = ∫ _ : Link4D (boxHalf4D M₀) → G,
            dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kh₀ u₀
            ∂(linkHaar4D G (boxHalf4D M₀)) := by simp
      _ ≤ ∫ U, dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kh₀ U
            ∂(linkHaar4D G (boxHalf4D M₀)) :=
          integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hBh_cont)
            fun U ↦ hu₀ (Set.mem_univ U)
  have hZf₀_pos : 0 < Z_f₀ := by
    unfold Z_f₀ dressedPartition4D
    obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hBf_cont.continuousOn
    calc (0 : ℝ) < dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kf₀ v₀ :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
      _ = ∫ _ : Link4D (boxFull4D M₀) → G,
            dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kf₀ v₀
            ∂(linkHaar4D G (boxFull4D M₀)) := by simp
      _ ≤ ∫ V, dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kf₀ V
            ∂(linkHaar4D G (boxFull4D M₀)) :=
          integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hBf_cont)
            fun V ↦ hv₀ (Set.mem_univ V)
  set I_eh := ∫ U, T.E_lf_h U ∂(linkHaar4D G (boxHalf4D M₀))
  set I_ef := ∫ V, T.E_lf_f V ∂(linkHaar4D G (boxFull4D M₀))
  set θ_h : ℝ := I_eh / (T.z_half * Z_h₀)
  set θ_f : ℝ := I_ef / (T.z_half ^ 2 * Z_f₀)
  have hden_h : 0 < T.z_half * Z_h₀ := mul_pos T.hz_half_pos hZh₀_pos
  have hden_f : 0 < T.z_half ^ 2 * Z_f₀ := mul_pos (pow_pos T.hz_half_pos 2) hZf₀_pos
  have hθ_h_le : |θ_h| ≤ 1 / 5120 := by
    rw [abs_div, abs_of_pos hden_h, div_le_iff₀ hden_h]
    exact abs_integral_le_integral_abs.trans htube.hElf_h_l1
  have hθ_f_le : |θ_f| ≤ 1 / 2560 := by
    rw [abs_div, abs_of_pos hden_f, div_le_iff₀ hden_f]
    exact abs_integral_le_integral_abs.trans htube.hElf_f_l1
  obtain ⟨h1θh_pos, hlog_θh⟩ := pos_and_abs_log_one_add_le_two_fcsi
    (hθ_h_le.trans (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 2))
  obtain ⟨h1θf_pos, hlog_θf⟩ := pos_and_abs_log_one_add_le_two_fcsi
    (hθ_f_le.trans (by norm_num : (1 / 2560 : ℝ) ≤ 1 / 2))
  let R_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦ T.R_wrap_h U + Real.log (1 + θ_h)
  let R_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦ T.R_wrap_f V + Real.log (1 + θ_f)
  have hRh_bd : ∀ U, |R_tot_h U| ≤ 1 / 1280 := fun U ↦ by
    calc |T.R_wrap_h U + Real.log (1 + θ_h)|
        ≤ |T.R_wrap_h U| + |Real.log (1 + θ_h)| := abs_add_le _ _
      _ ≤ 1 / 2560 + 2 * (1 / 5120) := add_le_add (htube.hRw_h_bd U)
          (hlog_θh.trans (mul_le_mul_of_nonneg_left hθ_h_le (by norm_num)))
      _ = 1 / 1280 := by norm_num
  have hRf_bd : ∀ V, |R_tot_f V| ≤ 2 * (1 / 1280) := fun V ↦ by
    calc |T.R_wrap_f V + Real.log (1 + θ_f)|
        ≤ |T.R_wrap_f V| + |Real.log (1 + θ_f)| := abs_add_le _ _
      _ ≤ 1 / 1280 + 2 * (1 / 2560) := add_le_add (htube.hRw_f_bd V)
          (hlog_θf.trans (mul_le_mul_of_nonneg_left hθ_f_le (by norm_num)))
      _ = 2 * (1 / 1280) := by norm_num
  have hPh_int : (∫ U, (T.sideTheory M₀).half U ∂(linkHaar4D G (boxHalf4D M₀))) =
      T.z_half * ((1 + θ_h) * Z_h₀) := by
    have h1 : (∫ U, (T.sideTheory M₀).half U ∂(linkHaar4D G (boxHalf4D M₀))) =
        (∫ U, T.z_half * dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kh₀ U
          ∂(linkHaar4D G (boxHalf4D M₀))) + I_eh := by
      simp_rw [T.hdensity_half]
      exact integral_add (integrable_continuous_linkHaar4D G (continuous_const.mul hBh_cont))
        (integrable_continuous_linkHaar4D G T.hE_h_cont)
    rw [h1, integral_const_mul]
    change T.z_half * Z_h₀ + I_eh = T.z_half * ((1 + θ_h) * Z_h₀)
    have hθZ : θ_h * (T.z_half * Z_h₀) = I_eh := div_mul_cancel₀ I_eh hden_h.ne'
    linear_combination -hθZ
  have hPf_int : (∫ V, (T.sideTheory M₀).full V ∂(linkHaar4D G (boxFull4D M₀))) =
      T.z_half ^ 2 * ((1 + θ_f) * Z_f₀) := by
    have h1 : (∫ V, (T.sideTheory M₀).full V ∂(linkHaar4D G (boxFull4D M₀))) =
        (∫ V, T.z_half ^ 2 * dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kf₀ V
          ∂(linkHaar4D G (boxFull4D M₀))) + I_ef := by
      simp_rw [T.hdensity_full]
      exact integral_add (integrable_continuous_linkHaar4D G (continuous_const.mul hBf_cont))
        (integrable_continuous_linkHaar4D G T.hE_f_cont)
    rw [h1, integral_const_mul]
    change T.z_half ^ 2 * Z_f₀ + I_ef = T.z_half ^ 2 * ((1 + θ_f) * Z_f₀)
    have hθZ : θ_f * (T.z_half ^ 2 * Z_f₀) = I_ef := div_mul_cancel₀ I_ef hden_f.ne'
    linear_combination -hθZ
  have hZt_h : dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxHalf4D M₀)
      (fun U ↦ localPatchAction4D T.Φ_loc U + R_tot_h U) = (1 + θ_h) * Z_h₀ := by
    unfold dressedPartition4D
    have hpt : ∀ U, dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + R_tot_h U') U =
        (1 + θ_h) * dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kh₀ U := fun U ↦ by
      unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only [R_tot_h, Kh₀]
      have hexp : T.c_rect * symanzikRectAction4D F.wilsonPlaq U +
          (localPatchAction4D T.Φ_loc U + (T.R_wrap_h U + Real.log (1 + θ_h))) =
          (T.c_rect * symanzikRectAction4D F.wilsonPlaq U +
            (localPatchAction4D T.Φ_loc U + T.R_wrap_h U)) + Real.log (1 + θ_h) := by ring
      rw [hexp, Real.exp_add, Real.exp_log h1θh_pos]; ring
    simp_rw [hpt]; exact integral_const_mul (1 + θ_h) _
  have hZt_f : dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxFull4D M₀)
      (fun V ↦ localPatchAction4D T.Φ_loc V + R_tot_f V) = (1 + θ_f) * Z_f₀ := by
    unfold dressedPartition4D
    have hpt : ∀ V, dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + R_tot_f V') V =
        (1 + θ_f) * dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect Kf₀ V := fun V ↦ by
      unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only [R_tot_f, Kf₀]
      have hexp : T.c_rect * symanzikRectAction4D F.wilsonPlaq V +
          (localPatchAction4D T.Φ_loc V + (T.R_wrap_f V + Real.log (1 + θ_f))) =
          (T.c_rect * symanzikRectAction4D F.wilsonPlaq V +
            (localPatchAction4D T.Φ_loc V + T.R_wrap_f V)) + Real.log (1 + θ_f) := by ring
      rw [hexp, Real.exp_add, Real.exp_log h1θf_pos]; ring
    simp_rw [hpt]; exact integral_const_mul (1 + θ_f) _
  have hdef_eq : GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ =
      dressedSwapDefect4D G F.wilsonPlaq T.β_eff T.c_rect M₀
        (fun U ↦ localPatchAction4D T.Φ_loc U + R_tot_h U)
        (fun V ↦ localPatchAction4D T.Φ_loc V + R_tot_f V) := by
    unfold GradedBridgeReduction4D.theoryDefect GradedBridgeReduction4D.pairDefect
      dressedSwapDefect4D
    rw [hPh_int, hPf_int, hZt_h, hZt_f,
      Real.log_mul T.hz_half_pos.ne' (mul_pos h1θh_pos hZh₀_pos).ne',
      Real.log_mul (pow_pos T.hz_half_pos 2).ne' (mul_pos h1θf_pos hZf₀_pos).ne',
      Real.log_pow]
    push_cast; ring
  rw [hdef_eq]
  have hwrap := dressedSwapDefect4D_add_wrap_le (L := M₀)
    F.continuous_wilsonPlaq T.β_eff T.c_rect
    (continuous_localPatchAction4D T.hΦ_cont) (T.hR_h_cont.add continuous_const)
    (continuous_localPatchAction4D T.hΦ_cont) (T.hR_f_cont.add continuous_const)
    hRh_bd hRf_bd
  exact hwrap.trans (by norm_num)

/-- **`FCSI4d` (`generalRangeCoupledExit_cold_of_dressedCutMid_cov`):**
    Welds `FCSI4c` (`generalRangeCoupledExit_defect_close_to_dressed`, `≤ 1 / 160`) with
    `CutSlabHeatBathCrossover4D.dressedCutMidSlab_swapDefect_le` (`≤ 384 * r₀ ^ 2 * M₀ ^ 6 * C_cov`)
    to prove `|theoryDefect G T.sideTheory M₀| ≤ 1 / 80` and
    `theoryDefect G T.sideTheory M₀ ≤ 1 / 80` whenever `6 * r₀ ≤ M₀` and
    `384 * (r₀ : ℝ) ^ 2 * (M₀ : ℝ) ^ 6 * C_cov ≤ 1 / 160`. -/
theorem generalRangeCoupledExit_cold_of_dressedCutMid_cov
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (B_Φ β_lo β_hi C_rect C_cov : ℝ) {M₀ : ℕ} [NeZero M₀]
    (hM₀ : 6 * r₀ ≤ M₀) (hC_nn : 0 ≤ C_cov)
    (hcov_small : 384 * (r₀ : ℝ) ^ 2 * (M₀ : ℝ) ^ 6 * C_cov ≤ 1 / 160)
    (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀)
    (htube : InGeneralRangeCoupledExitTube G F r₀ B_Φ β_lo β_hi C_rect T)
    (hcov_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ r₀,
      ∀ y ∈ dressedMidSites4D (boxHalf4D M₀) M₀ r₀,
        |gibbsCov (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
            F.wilsonPlaq T.β_eff T.c_rect T.Φ_loc τ u)
          (dressedSiteTerm F.wilsonPlaq T.β_eff T.c_rect T.Φ_loc x)
          (dressedSiteTerm F.wilsonPlaq T.β_eff T.c_rect T.Φ_loc y)| ≤ C_cov)
    (hcov_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ r₀,
      ∀ y ∈ dressedMidSites4D (boxFull4D M₀) M₀ r₀,
        |gibbsCov (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
            F.wilsonPlaq T.β_eff T.c_rect T.Φ_loc τ u)
          (dressedSiteTerm F.wilsonPlaq T.β_eff T.c_rect T.Φ_loc (embedSite0 M₀ x))
          (dressedSiteTerm F.wilsonPlaq T.β_eff T.c_rect T.Φ_loc y)| ≤ C_cov) :
    GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ ≤ 1 / 80 := by
  have hclose := generalRangeCoupledExit_defect_close_to_dressed G F r₀ B_Φ β_lo β_hi C_rect M₀ T
    htube
  have hs_abs : ∀ g : G, |F.wilsonPlaq g| ≤ (d : ℝ) := abs_charPlaq_le_dim G F.rep
  have hslab := dressedCutMidSlab_swapDefect_le htube.hr₀ hM₀ F.continuous_wilsonPlaq hs_abs
    T.β_eff T.c_rect T.hΦ_cont htube.hΦ_bd hC_nn hcov_half hcov_full
  have hdr_le : |dressedSwapDefect4D G F.wilsonPlaq T.β_eff T.c_rect M₀
      (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤ 1 / 160 :=
    hslab.trans hcov_small
  have htri : |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀| ≤ 1 / 80 := by
    calc |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀|
        = |(GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ -
            dressedSwapDefect4D G F.wilsonPlaq T.β_eff T.c_rect M₀
              (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)) +
            dressedSwapDefect4D G F.wilsonPlaq T.β_eff T.c_rect M₀
              (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| := by ring_nf
      _ ≤ |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ -
            dressedSwapDefect4D G F.wilsonPlaq T.β_eff T.c_rect M₀
              (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| +
          |dressedSwapDefect4D G F.wilsonPlaq T.β_eff T.c_rect M₀
            (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| := abs_add_le _ _
      _ ≤ 1 / 160 + 1 / 160 := add_le_add hclose hdr_le
      _ = 1 / 80 := by norm_num
  exact (le_abs_self _).trans htri

end

end Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
