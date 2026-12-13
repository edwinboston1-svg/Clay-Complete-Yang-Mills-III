/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockHessianDecay4D
import Aperanton.DressedBlockedTheory4D

/-!
# Sharp non-tree Hessian quadratic bounds and parity Demko-Moss-Smith inverse decay
(`Aperanton.SharpNonTreeCombesThomas4D`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 31,
rows `SNTCT1` to `SNTCT5`.

## What this file proves

* **`SNTCT1` (`symm_matrix_inv_exp_decay_arcosh`, `symm_natDist_range_one_inv_exp_decay`,
  `demkoMossSmithRate`, `parity_reaches_demkoMossSmithRate`,
  `legacy_nonTreeHessMat_parity_decay`):**
  Symmetric quadratic-form `arcosh` Combes–Thomas for range-`R` matrices, and the exact `(-1)^n`
  parity sign identity `cosh(κ(n_i - n_j)) = ((cosh κ + 1)/2) - ((cosh κ - 1)/2)(-1)^{n_i + n_j}`
  on range-`1` integer pseudometrics `dNat : I → I → ℕ`. Eliminates both the `O(κ)` linear
  commutator and the `3,969` neighbor-count factor, reaching 100% of the Demko–Moss–Smith Chebyshev
  rate `demkoMossSmithRate c_lo c_hi = log ((√c_hi + √c_lo) / (√c_hi - √c_lo))` as `δ ↓ 0` by pure
  elementary algebra, and speeding up the legacy `(1/46208, 6272)` decay rate at `a = 8` by more
  than `1.5 × 10⁸ ×` (`1 / 15000 > 1.5 × 10⁸ * nonTreeCTRate 8`).
* **`SNTCT2` (`plaqCurl_sum_sq_le_24`, `stapledAvg_sum_sq_le_25_nonTree`, `sharpNonTreeUpperConst`,
  `quadFormMat_nonTreeHessMat_le_sharpUpper`, `exists_mode_quadFormMat_ge_twelve`):**
  Sparse `24 + 25 a` quadratic upper bound (`= 224` at `a = 8` vs `6272`), paired with an explicit
  staggered `0`-exit mode whose quadratic form equals `12 * ∑ (φ i) ^ 2` for every `a : ℝ`.
* **`SNTCT3` (`intraNonTree_sum_sq_le_twelve_intraPlaq`, `sharpNonTree_plaq_stapled_sum_le`,
  `sharpNonTreeCoercivityConst`, `quadFormMat_nonTreeHessMat_ge_sharpCoercivity`,
  `toronCellMode_quadFormMat_eq_div_eight`):**
  Sharp `min (1 / 364) (a / 64)` tree-gauge coercivity (`127×` tighter than `1 / 46208`), paired
  with the non-zero `0`-exit toron mode `toronCellMode Nc` proving
  `quadFormMat (nonTreeHessMat Nc a) (toronCellMode Nc) = (a / 8) * ∑ (toronCellMode Nc i) ^ 2`
  (`= 0` at `a = 0` and `= 1 * ∑ (φ i) ^ 2 < 3 * ∑ (φ i) ^ 2` at `a = aBlockUV = 8`), two-sidedly
  refuting naive transfer of the `[3, 11]` frozen-face interior spectrum to `49 |Nc|` modes.
* **`SNTCT4` (`sharpNonTreeCTRate`, `sharpNonTreeCTRate_pos`, `sharpNonTreeCTRate_aBlockUV_ge`,
  `nonTreeHessMat_inv_sharp_decay`, `scaled_nonTreeHessMat_inv_sharp_decay`):**
  Explicit rate `sharpNonTreeCTRate a = (1 / 2) * demkoMossSmithRate c_lo c_hi` satisfying
  `1 / 300 ≤ sharpNonTreeCTRate aBlockUV` (`> 7 × 10⁹ * nonTreeCTRate aBlockUV`), `Nc`-uniform
  inverse decay at `δ = c_lo / 2`, and the `a = 0` singular-determinant foil.
* **`SNTCT5` (`coarseSiteInfDist`, `cellStapledMat`, `sharpSchurCoarseMat`,
  `sharpSchurCoarseMat_offDiag_exp_decay`):**
  Upgrades the off-diagonal Combes–Thomas decay of the `4 |Nc| × 4 |Nc|` coarse tree-gauge Schur
  matrix to rate `sharpNonTreeCTRate a`.

## What this file does not prove

* Every theorem in `SNTCT1`–`SNTCT5` is a statement of finite-dimensional linear algebra, matrices,
  and quadratic forms on `ℝ`. None of them bounds a curved non-abelian Haar integral on `linkHaar4D`
  or controls the nonlinear remainder of a renormalization-group step on compact Lie groups.
* Repairing the Gaussian decay rate from `4.35 × 10⁻¹³` to `≥ 1 / 300` compresses the Gaussian
  truncation range `r₀`, while leaving the four-dimensional weak-to-strong crossover open.
* `(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SharpNonTreeCombesThomas4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.DressedBlockedTheory4D

noncomputable section

/-! ## Section 1 (`SNTCT1`): `arcosh` and Exact `(-1)^n` Parity Demko-Moss-Smith Combes-Thomas -/

private lemma cosh_sub_one_nonneg_sntct (t : ℝ) : 0 ≤ Real.cosh t - 1 := by
  linarith [Real.one_le_cosh t]

private lemma cosh_le_cosh_of_abs_le_sntct {s t : ℝ} (h : |s| ≤ t) :
    Real.cosh s ≤ Real.cosh t := by
  have ht : 0 ≤ t := (abs_nonneg s).trans h
  exact Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg ht])

private lemma exp_add_exp_neg_eq_two_cosh_sntct (t : ℝ) :
    Real.exp t + Real.exp (-t) = 2 * Real.cosh t := by
  rw [Real.cosh_eq]
  ring

private lemma isUnit_det_of_coercive_sntct {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) {c_lo : ℝ} (hc : 0 < c_lo)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H v) :
    IsUnit H.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨u, hu_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hq0 : quadFormMat H u = 0 := by
    unfold quadFormMat
    have hd : (∑ i : I, ∑ j : I, u i * H i j * u j) =
        ∑ i : I, u i * (H.mulVec u) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hd, hmul0]
    simp
  have hle := hco u
  rw [hq0] at hle
  have hsum_nn : 0 ≤ ∑ i : I, (u i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum0 : ∑ i : I, (u i) ^ 2 = 0 := by nlinarith
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (u i)).mp hsum0
  apply hu_ne
  funext i
  exact sq_eq_zero_iff.mp (hall0 i (Finset.mem_univ i))

private lemma row_col_split_sum_sntct {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (W : I → I → ℝ) (Cκ : ℝ) :
    (∑ i : I, ∑ j : I,
        ((v i ^ 2 + v j ^ 2) / 2) * (if i = j then (0 : ℝ) else W i j * Cκ)) =
      (Cκ / 2) * (∑ i : I, v i ^ 2 * (∑ j : I, if i = j then (0 : ℝ) else W i j)) +
      (Cκ / 2) * (∑ j : I, v j ^ 2 * (∑ i : I, if i = j then (0 : ℝ) else W i j)) := by
  have hrew : ∀ i j : I,
      ((v i ^ 2 + v j ^ 2) / 2) * (if i = j then (0 : ℝ) else W i j * Cκ) =
        (Cκ / 2) * (v i ^ 2 * (if i = j then (0 : ℝ) else W i j)) +
        (Cκ / 2) * (v j ^ 2 * (if i = j then (0 : ℝ) else W i j)) := fun i j ↦ by
    by_cases h : i = j
    · simp [h]
    · simp [h]; ring
  have h1 : (∑ i : I, ∑ j : I, (Cκ / 2) * (v i ^ 2 * (if i = j then (0 : ℝ) else W i j))) =
      (Cκ / 2) * (∑ i : I, v i ^ 2 * (∑ j : I, if i = j then (0 : ℝ) else W i j)) := by
    calc (∑ i : I, ∑ j : I, (Cκ / 2) * (v i ^ 2 * (if i = j then (0 : ℝ) else W i j)))
        = ∑ i : I, (Cκ / 2) * (v i ^ 2 * (∑ j : I, if i = j then (0 : ℝ) else W i j)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
      _ = (Cκ / 2) * (∑ i : I, v i ^ 2 * (∑ j : I, if i = j then (0 : ℝ) else W i j)) := by
          rw [← Finset.mul_sum]
  have h2 : (∑ i : I, ∑ j : I, (Cκ / 2) * (v j ^ 2 * (if i = j then (0 : ℝ) else W i j))) =
      (Cκ / 2) * (∑ j : I, v j ^ 2 * (∑ i : I, if i = j then (0 : ℝ) else W i j)) := by
    rw [Finset.sum_comm]
    calc (∑ j : I, ∑ i : I, (Cκ / 2) * (v j ^ 2 * (if i = j then (0 : ℝ) else W i j)))
        = ∑ j : I, (Cκ / 2) * (v j ^ 2 * (∑ i : I, if i = j then (0 : ℝ) else W i j)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
      _ = (Cκ / 2) * (∑ j : I, v j ^ 2 * (∑ i : I, if i = j then (0 : ℝ) else W i j)) := by
          rw [← Finset.mul_sum]
  calc (∑ i : I, ∑ j : I,
          ((v i ^ 2 + v j ^ 2) / 2) * (if i = j then (0 : ℝ) else W i j * Cκ))
      = ∑ i : I, ∑ j : I,
          ((Cκ / 2) * (v i ^ 2 * (if i = j then (0 : ℝ) else W i j)) +
            (Cκ / 2) * (v j ^ 2 * (if i = j then (0 : ℝ) else W i j))) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hrew i j
    _ = (∑ i : I, ∑ j : I, (Cκ / 2) * (v i ^ 2 * (if i = j then (0 : ℝ) else W i j))) +
        (∑ i : I, ∑ j : I, (Cκ / 2) * (v j ^ 2 * (if i = j then (0 : ℝ) else W i j))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
    _ = (Cκ / 2) * (∑ i : I, v i ^ 2 * (∑ j : I, if i = j then (0 : ℝ) else W i j)) +
        (Cκ / 2) * (∑ j : I, v j ^ 2 * (∑ i : I, if i = j then (0 : ℝ) else W i j)) := by
        rw [h1, h2]

/-- **SNTCT1a (`symm_matrix_inv_exp_decay_arcosh`):**
    For any real symmetric matrix `H : Matrix I I ℝ` (`Hᵀ = H`) with coercivity
    `c_lo * ∑ i, (v i) ^ 2 ≤ quadFormMat H v` (`0 < c_lo`), range `R` (`0 ≤ R`) under a
    pseudometric `d : I → I → ℝ`, off-diagonal row bound `∑_{j ≠ i} |H i j| ≤ R₁`, and margin
    `0 < δ ≤ c_lo`, every rate `0 ≤ κ` satisfying `(Real.cosh (κ * R) - 1) * R₁ ≤ c_lo - δ`
    gives `IsUnit H.det` and `|H⁻¹ x y| ≤ (1 / δ) * Real.exp (-κ * d x y)`. -/
theorem symm_matrix_inv_exp_decay_arcosh
    {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → I → ℝ)
    (hd_self : ∀ x : I, d x x = 0)
    (hd_symm : ∀ x y : I, d x y = d y x)
    (hd_tri : ∀ x y z : I, d x z ≤ d x y + d y z)
    (H : Matrix I I ℝ) (hH_symm : ∀ i j : I, H i j = H j i)
    {c_lo R R₁ δ κ : ℝ} (hc_lo : 0 < c_lo) (_hR : 0 ≤ R)
    (hδ_pos : 0 < δ) (_hδ_le : δ ≤ c_lo) (hκ : 0 ≤ κ)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H v)
    (hrange : ∀ i j : I, R < d i j → H i j = 0)
    (hrow : ∀ i : I, (∑ j : I, if i = j then (0 : ℝ) else |H i j|) ≤ R₁)
    (hκ_cond : (Real.cosh (κ * R) - 1) * R₁ ≤ c_lo - δ) :
    IsUnit H.det ∧
    ∀ x y : I, |H⁻¹ x y| ≤ (1 / δ) * Real.exp (-κ * d x y) := by
  have hdet : IsUnit H.det := isUnit_det_of_coercive_sntct H hc_lo hco
  refine ⟨hdet, fun x₀ y₀ ↦ ?_⟩
  let u : I → ℝ := fun i ↦ H⁻¹ i y₀
  have hHu : ∀ i : I, (H.mulVec u) i = if i = y₀ then 1 else 0 := fun i ↦ by
    have hmul : (H * H⁻¹) i y₀ = (1 : Matrix I I ℝ) i y₀ := by
      rw [Matrix.mul_nonsing_inv H hdet]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, u, Matrix.one_apply] using hmul
  let φ : I → ℝ := fun i ↦ d i y₀
  let w : I → ℝ := fun i ↦ Real.exp (κ * φ i)
  let v : I → ℝ := fun i ↦ w i * u i
  have hw_pos : ∀ i : I, 0 < w i := fun i ↦ Real.exp_pos _
  have hwy0 : w y₀ = 1 := by simp [w, φ, hd_self]
  let S : ℝ := ∑ i : I, v i * (w i * (H.mulVec u) i)
  have hS_rhs : S = v y₀ := by
    dsimp [S]
    have hpt : ∀ i : I,
        v i * (w i * (H.mulVec u) i) = if i = y₀ then v y₀ else 0 := fun i ↦ by
      rw [hHu i]
      by_cases hi : i = y₀
      · subst hi; simp [hwy0]
      · simp [hi]
    simp [hpt]
  have hS_exp : S = ∑ i : I, ∑ j : I,
      v i * v j * H i j * Real.exp (κ * (φ i - φ j)) := by
    dsimp [S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hu_j : u j = (w j)⁻¹ * v j := by
      dsimp [v]; rw [inv_mul_cancel_left₀ (hw_pos j).ne']
    have hexp_diff : w i * (w j)⁻¹ = Real.exp (κ * (φ i - φ j)) := by
      dsimp [w]
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    rw [hu_j]
    calc v i * (w i * (H i j * ((w j)⁻¹ * v j)))
        = v i * v j * H i j * (w i * (w j)⁻¹) := by ring
      _ = v i * v j * H i j * Real.exp (κ * (φ i - φ j)) := by rw [hexp_diff]
  have hS_swap : S = ∑ i : I, ∑ j : I,
      v i * v j * H i j * Real.exp (-(κ * (φ i - φ j))) := by
    rw [hS_exp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hH_symm j i]
    have hneg : κ * (φ j - φ i) = -(κ * (φ i - φ j)) := by ring
    rw [hneg]; ring
  have hS_cosh : S = quadFormMat H v +
      ∑ i : I, ∑ j : I,
        v i * v j * H i j * (Real.cosh (κ * (φ i - φ j)) - 1) := by
    have h2S : 2 * S = 2 * ∑ i : I, ∑ j : I,
        v i * v j * H i j * Real.cosh (κ * (φ i - φ j)) := by
      calc 2 * S = S + S := two_mul S
        _ = (∑ i : I, ∑ j : I, v i * v j * H i j * Real.exp (κ * (φ i - φ j))) +
            (∑ i : I, ∑ j : I, v i * v j * H i j * Real.exp (-(κ * (φ i - φ j)))) := by
              rw [← hS_exp, ← hS_swap]
        _ = ∑ i : I, ∑ j : I, v i * v j * H i j *
              (Real.exp (κ * (φ i - φ j)) + Real.exp (-(κ * (φ i - φ j)))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 2 * ∑ i : I, ∑ j : I, v i * v j * H i j * Real.cosh (κ * (φ i - φ j)) := by
              simp_rw [exp_add_exp_neg_eq_two_cosh_sntct]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hS1 : S = ∑ i : I, ∑ j : I,
        v i * v j * H i j * Real.cosh (κ * (φ i - φ j)) := by linarith
    rw [hS1]
    unfold quadFormMat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let Cκ := Real.cosh (κ * R) - 1
  have hCκ_nn : 0 ≤ Cκ := cosh_sub_one_nonneg_sntct (κ * R)
  have hterm_le : ∀ i j : I,
      |v i * v j * H i j * (Real.cosh (κ * (φ i - φ j)) - 1)| ≤
        ((v i ^ 2 + v j ^ 2) / 2) * (if i = j then (0 : ℝ) else |H i j| * Cκ) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij]
      by_cases h0 : H i j = 0
      · rw [h0]; simp
      · have hd_le : d i j ≤ R := le_of_not_gt fun hgt ↦ h0 (hrange i j hgt)
        have hdiff_le : |φ i - φ j| ≤ d i j := by
          dsimp [φ]
          rw [abs_le]
          refine ⟨?_, by linarith [hd_tri i j y₀]⟩
          have ht := hd_tri j i y₀
          rw [hd_symm j i] at ht
          linarith
        have harg_le : |κ * (φ i - φ j)| ≤ κ * R := by
          rw [abs_mul, abs_of_nonneg hκ]
          exact mul_le_mul_of_nonneg_left (hdiff_le.trans hd_le) hκ
        have hc_le : Real.cosh (κ * (φ i - φ j)) - 1 ≤ Cκ := by
          dsimp [Cκ]
          linarith [cosh_le_cosh_of_abs_le_sntct harg_le]
        have hc_nn : 0 ≤ Real.cosh (κ * (φ i - φ j)) - 1 := cosh_sub_one_nonneg_sntct _
        have habs_vv : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
        calc |v i * v j * H i j * (Real.cosh (κ * (φ i - φ j)) - 1)|
            = |v i * v j| * (|H i j| * (Real.cosh (κ * (φ i - φ j)) - 1)) := by
                rw [abs_mul, abs_mul, abs_of_nonneg hc_nn, mul_assoc]
          _ ≤ ((v i ^ 2 + v j ^ 2) / 2) * (|H i j| * Cκ) :=
              mul_le_mul habs_vv
                (mul_le_mul_of_nonneg_left hc_le (abs_nonneg _))
                (mul_nonneg (abs_nonneg _) hc_nn)
                (by positivity)
  have hpert_abs : |∑ i : I, ∑ j : I,
        v i * v j * H i j * (Real.cosh (κ * (φ i - φ j)) - 1)| ≤
      (Cκ * R₁) * ∑ i : I, (v i) ^ 2 := by
    have h1 : |∑ i : I, ∑ j : I,
          v i * v j * H i j * (Real.cosh (κ * (φ i - φ j)) - 1)| ≤
        ∑ i : I, ∑ j : I,
          ((v i ^ 2 + v j ^ 2) / 2) * (if i = j then (0 : ℝ) else |H i j| * Cκ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_le i j)
    have hcol : ∀ j : I,
        (∑ i : I, if i = j then (0 : ℝ) else |H i j|) ≤ R₁ := fun j ↦ by
      have heq : (∑ i : I, if i = j then (0 : ℝ) else |H i j|) =
          ∑ i : I, if j = i then (0 : ℝ) else |H j i| :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases h : i = j
          · subst h; simp
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hH_symm i j]
      rw [heq]; exact hrow j
    have hsplit := row_col_split_sum_sntct v (fun i j ↦ |H i j|) Cκ
    have hrow_sum : (∑ i : I, v i ^ 2 * (∑ j : I, if i = j then (0 : ℝ) else |H i j|)) ≤
        R₁ * ∑ i : I, v i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm R₁ (v i ^ 2)]
      exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg (v i))
    have hcol_sum : (∑ j : I, v j ^ 2 * (∑ i : I, if i = j then (0 : ℝ) else |H i j|)) ≤
        R₁ * ∑ j : I, v j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm R₁ (v j ^ 2)]
      exact mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg (v j))
    refine h1.trans ?_
    rw [hsplit]
    have ha := mul_le_mul_of_nonneg_left hrow_sum (by linarith : 0 ≤ Cκ / 2)
    have hb := mul_le_mul_of_nonneg_left hcol_sum (by linarith : 0 ≤ Cκ / 2)
    linarith
  set Nv := Real.sqrt (∑ i : I, (v i) ^ 2)
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  have hNv_sq : Nv ^ 2 = ∑ i : I, (v i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS_lb : δ * Nv ^ 2 ≤ S := by
    have hq := hco v
    have hp := neg_abs_le (∑ i : I, ∑ j : I,
      v i * v j * H i j * (Real.cosh (κ * (φ i - φ j)) - 1))
    have hc_mul : (Cκ * R₁) * Nv ^ 2 ≤ (c_lo - δ) * Nv ^ 2 :=
      mul_le_mul_of_nonneg_right hκ_cond (sq_nonneg Nv)
    rw [hNv_sq] at hc_mul ⊢
    linarith [hS_cosh]
  have hv_le_Nv : ∀ i : I, |v i| ≤ Nv := fun i ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hS_ub : S ≤ Nv := by
    rw [hS_rhs]
    exact (le_abs_self _).trans (hv_le_Nv y₀)
  have hNv_le : Nv ≤ 1 / δ := by
    have h1 : δ * Nv ^ 2 ≤ Nv := hS_lb.trans hS_ub
    rcases eq_or_lt_of_le hNv_nn with h0 | hpos
    · rw [← h0]; positivity
    · have h2 : δ * Nv ≤ 1 := by nlinarith
      rw [le_div_iff₀ hδ_pos]
      linarith
  have hx0 : w x₀ * |H⁻¹ x₀ y₀| ≤ 1 / δ := by
    have hv_x0 : |v x₀| = w x₀ * |H⁻¹ x₀ y₀| := by
      dsimp [v, u]; rw [abs_mul, abs_of_pos (hw_pos x₀)]
    rw [← hv_x0]
    exact (hv_le_Nv x₀).trans hNv_le
  have hexp_inv : w x₀ * Real.exp (-κ * d x₀ y₀) = 1 := by
    dsimp [w, φ]
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc |H⁻¹ x₀ y₀|
      = (w x₀ * |H⁻¹ x₀ y₀|) * Real.exp (-κ * d x₀ y₀) := by
          calc |H⁻¹ x₀ y₀| = 1 * |H⁻¹ x₀ y₀| := (one_mul _).symm
            _ = (w x₀ * Real.exp (-κ * d x₀ y₀)) * |H⁻¹ x₀ y₀| := by rw [hexp_inv]
            _ = (w x₀ * |H⁻¹ x₀ y₀|) * Real.exp (-κ * d x₀ y₀) := by ring
    _ ≤ (1 / δ) * Real.exp (-κ * d x₀ y₀) :=
        mul_le_mul_of_nonneg_right hx0 (Real.exp_pos _).le

private lemma cosh_nat_diff_le_one_eq_sntct {a b : ℕ}
    (h : a ≤ b + 1 ∧ b ≤ a + 1) (κ : ℝ) :
    Real.cosh (κ * ((a : ℝ) - (b : ℝ))) =
      ((Real.cosh κ + 1) / 2) -
        ((Real.cosh κ - 1) / 2) * ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) := by
  have hcases : a = b ∨ a = b + 1 ∨ b = a + 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · have h1 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [sub_self, mul_zero, Real.cosh_zero, h1]
    ring
  · have h1 : (-1 : ℝ) ^ (b + 1) * (-1 : ℝ) ^ b = -1 := by
      rw [pow_succ, mul_comm ((-1 : ℝ) ^ b) (-1), mul_assoc, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, mul_one]
    have hd : ((b + 1 : ℕ) : ℝ) - (b : ℝ) = 1 := by push_cast; ring
    rw [hd, mul_one, h1]
    ring
  · have h1 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ (a + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hd : (a : ℝ) - ((a + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
    rw [hd, mul_neg_one, Real.cosh_neg, h1]
    ring

/-- **SNTCT1b (`symm_natDist_range_one_inv_exp_decay`):**
    Exact `(-1)^n` parity range-`1` Combes–Thomas: for any real symmetric `H : Matrix I I ℝ`
    with `c_lo * ∑ v_i^2 ≤ quadFormMat H v ≤ c_hi * ∑ v_i^2` (`0 < c_lo`) and range `1` under
    `dNat : I → I → ℕ`, every margin `0 < δ ≤ c_lo` and rate `0 ≤ κ` satisfying
    `(Real.cosh κ - 1) * (c_hi - c_lo) ≤ 2 * (c_lo - δ)` gives `IsUnit H.det` and
    `|H⁻¹ x y| ≤ (1 / δ) * Real.exp (-κ * (dNat x y : ℝ))`. -/
theorem symm_natDist_range_one_inv_exp_decay
    {I : Type*} [Fintype I] [DecidableEq I]
    (dNat : I → I → ℕ)
    (hd_self : ∀ x : I, dNat x x = 0)
    (hd_symm : ∀ x y : I, dNat x y = dNat y x)
    (hd_tri : ∀ x y z : I, dNat x z ≤ dNat x y + dNat y z)
    (H : Matrix I I ℝ) (hH_symm : ∀ i j : I, H i j = H j i)
    {c_lo c_hi δ κ : ℝ} (hc_lo : 0 < c_lo)
    (hδ_pos : 0 < δ) (_hδ_le : δ ≤ c_lo) (_hκ : 0 ≤ κ)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H v)
    (hub : ∀ v : I → ℝ, quadFormMat H v ≤ c_hi * (∑ i : I, (v i) ^ 2))
    (hrange : ∀ i j : I, 1 < dNat i j → H i j = 0)
    (hκ_cond : (Real.cosh κ - 1) * (c_hi - c_lo) ≤ 2 * (c_lo - δ)) :
    IsUnit H.det ∧
    ∀ x y : I, |H⁻¹ x y| ≤ (1 / δ) * Real.exp (-κ * (dNat x y : ℝ)) := by
  have hdet : IsUnit H.det := isUnit_det_of_coercive_sntct H hc_lo hco
  refine ⟨hdet, fun x₀ y₀ ↦ ?_⟩
  let u : I → ℝ := fun i ↦ H⁻¹ i y₀
  have hHu : ∀ i : I, (H.mulVec u) i = if i = y₀ then 1 else 0 := fun i ↦ by
    have hmul : (H * H⁻¹) i y₀ = (1 : Matrix I I ℝ) i y₀ := by
      rw [Matrix.mul_nonsing_inv H hdet]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, u, Matrix.one_apply] using hmul
  let n : I → ℕ := fun i ↦ dNat i y₀
  let φ : I → ℝ := fun i ↦ (n i : ℝ)
  let w : I → ℝ := fun i ↦ Real.exp (κ * φ i)
  let v : I → ℝ := fun i ↦ w i * u i
  let vAlt : I → ℝ := fun i ↦ (-1 : ℝ) ^ (n i) * v i
  have hw_pos : ∀ i : I, 0 < w i := fun i ↦ Real.exp_pos _
  have hwy0 : w y₀ = 1 := by simp [w, φ, n, hd_self]
  let S : ℝ := ∑ i : I, v i * (w i * (H.mulVec u) i)
  have hS_rhs : S = v y₀ := by
    dsimp [S]
    have hpt : ∀ i : I,
        v i * (w i * (H.mulVec u) i) = if i = y₀ then v y₀ else 0 := fun i ↦ by
      rw [hHu i]
      by_cases hi : i = y₀
      · subst hi; simp [hwy0]
      · simp [hi]
    simp [hpt]
  have hS_exp : S = ∑ i : I, ∑ j : I,
      v i * v j * H i j * Real.exp (κ * (φ i - φ j)) := by
    dsimp [S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hu_j : u j = (w j)⁻¹ * v j := by
      dsimp [v]; rw [inv_mul_cancel_left₀ (hw_pos j).ne']
    have hexp_diff : w i * (w j)⁻¹ = Real.exp (κ * (φ i - φ j)) := by
      dsimp [w]
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    rw [hu_j]
    calc v i * (w i * (H i j * ((w j)⁻¹ * v j)))
        = v i * v j * H i j * (w i * (w j)⁻¹) := by ring
      _ = v i * v j * H i j * Real.exp (κ * (φ i - φ j)) := by rw [hexp_diff]
  have hS_swap : S = ∑ i : I, ∑ j : I,
      v i * v j * H i j * Real.exp (-(κ * (φ i - φ j))) := by
    rw [hS_exp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hH_symm j i]
    have hneg : κ * (φ j - φ i) = -(κ * (φ i - φ j)) := by ring
    rw [hneg]; ring
  have hS_cosh : S = ∑ i : I, ∑ j : I,
      v i * v j * H i j * Real.cosh (κ * (φ i - φ j)) := by
    have h2S : 2 * S = 2 * ∑ i : I, ∑ j : I,
        v i * v j * H i j * Real.cosh (κ * (φ i - φ j)) := by
      calc 2 * S = S + S := two_mul S
        _ = (∑ i : I, ∑ j : I, v i * v j * H i j * Real.exp (κ * (φ i - φ j))) +
            (∑ i : I, ∑ j : I, v i * v j * H i j * Real.exp (-(κ * (φ i - φ j)))) := by
              rw [← hS_exp, ← hS_swap]
        _ = ∑ i : I, ∑ j : I, v i * v j * H i j *
              (Real.exp (κ * (φ i - φ j)) + Real.exp (-(κ * (φ i - φ j)))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 2 * ∑ i : I, ∑ j : I, v i * v j * H i j * Real.cosh (κ * (φ i - φ j)) := by
              simp_rw [exp_add_exp_neg_eq_two_cosh_sntct]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hS_parity : S = ((Real.cosh κ + 1) / 2) * quadFormMat H v -
      ((Real.cosh κ - 1) / 2) * quadFormMat H vAlt := by
    rw [hS_cosh]
    unfold quadFormMat
    have hterm : ∀ i j : I,
        v i * v j * H i j * Real.cosh (κ * (φ i - φ j)) =
          ((Real.cosh κ + 1) / 2) * (v i * H i j * v j) -
            ((Real.cosh κ - 1) / 2) * (vAlt i * H i j * vAlt j) := fun i j ↦ by
      by_cases h0 : H i j = 0
      · simp [h0]
      · have hd1 : dNat i j ≤ 1 := Nat.le_of_not_lt fun hgt ↦ h0 (hrange i j hgt)
        have htri1 : n i ≤ n j + 1 := by
          have ht := hd_tri i j y₀; dsimp [n]; omega
        have htri2 : n j ≤ n i + 1 := by
          have ht := hd_tri j i y₀; rw [hd_symm j i] at ht; dsimp [n]; omega
        have hc := cosh_nat_diff_le_one_eq_sntct ⟨htri1, htri2⟩ κ
        dsimp [φ, vAlt]
        rw [hc]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hvAlt_norm : (∑ i : I, (vAlt i) ^ 2) = ∑ i : I, (v i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp [vAlt]
      rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  set Nv := Real.sqrt (∑ i : I, (v i) ^ 2)
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  have hNv_sq : Nv ^ 2 = ∑ i : I, (v i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS_lb : δ * Nv ^ 2 ≤ S := by
    have hc_plus : 0 ≤ (Real.cosh κ + 1) / 2 := by linarith [Real.one_le_cosh κ]
    have hc_minus : 0 ≤ (Real.cosh κ - 1) / 2 := by linarith [cosh_sub_one_nonneg_sntct κ]
    have h1 := mul_le_mul_of_nonneg_left (hco v) hc_plus
    have h2 := mul_le_mul_of_nonneg_left (hub vAlt) hc_minus
    rw [hvAlt_norm, ← hNv_sq] at h2
    rw [← hNv_sq] at h1
    have h3 : δ * Nv ^ 2 ≤
        (((Real.cosh κ + 1) / 2) * c_lo - ((Real.cosh κ - 1) / 2) * c_hi) * Nv ^ 2 := by
      have hcoef : δ ≤
          ((Real.cosh κ + 1) / 2) * c_lo - ((Real.cosh κ - 1) / 2) * c_hi := by
        linarith [hκ_cond]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg Nv)
    rw [hS_parity]
    linarith
  have hv_le_Nv : ∀ i : I, |v i| ≤ Nv := fun i ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hS_ub : S ≤ Nv := by
    rw [hS_rhs]
    exact (le_abs_self _).trans (hv_le_Nv y₀)
  have hNv_le : Nv ≤ 1 / δ := by
    have h1 : δ * Nv ^ 2 ≤ Nv := hS_lb.trans hS_ub
    rcases eq_or_lt_of_le hNv_nn with h0 | hpos
    · rw [← h0]; positivity
    · have h2 : δ * Nv ≤ 1 := by nlinarith
      rw [le_div_iff₀ hδ_pos]
      linarith
  have hx0 : w x₀ * |H⁻¹ x₀ y₀| ≤ 1 / δ := by
    have hv_x0 : |v x₀| = w x₀ * |H⁻¹ x₀ y₀| := by
      dsimp [v, u]; rw [abs_mul, abs_of_pos (hw_pos x₀)]
    rw [← hv_x0]
    exact (hv_le_Nv x₀).trans hNv_le
  have hexp_inv : w x₀ * Real.exp (-κ * (dNat x₀ y₀ : ℝ)) = 1 := by
    have hds : dNat x₀ y₀ = n x₀ := rfl
    dsimp [w, φ]
    rw [← hds, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc |H⁻¹ x₀ y₀|
      = (w x₀ * |H⁻¹ x₀ y₀|) * Real.exp (-κ * (dNat x₀ y₀ : ℝ)) := by
          calc |H⁻¹ x₀ y₀| = 1 * |H⁻¹ x₀ y₀| := (one_mul _).symm
            _ = (w x₀ * Real.exp (-κ * (dNat x₀ y₀ : ℝ))) * |H⁻¹ x₀ y₀| := by
                rw [hexp_inv]
            _ = (w x₀ * |H⁻¹ x₀ y₀|) * Real.exp (-κ * (dNat x₀ y₀ : ℝ)) := by ring
    _ ≤ (1 / δ) * Real.exp (-κ * (dNat x₀ y₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right hx0 (Real.exp_pos _).le

/-- Exact Demko–Moss–Smith Chebyshev decay rate on `[c_lo, c_hi]` for range-`1` graphs. -/
def demkoMossSmithRate (c_lo c_hi : ℝ) : ℝ :=
  Real.log ((Real.sqrt c_hi + Real.sqrt c_lo) / (Real.sqrt c_hi - Real.sqrt c_lo))

/-- **SNTCT1c (`parity_reaches_demkoMossSmithRate`):**
    As `δ ↓ 0`, `symm_natDist_range_one_inv_exp_decay` achieves every rate
    `0 ≤ κ < demkoMossSmithRate c_lo c_hi` with zero Chebyshev polynomial recursion. -/
theorem parity_reaches_demkoMossSmithRate {c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hlt : c_lo < c_hi) :
    0 < demkoMossSmithRate c_lo c_hi ∧
    ∀ {κ : ℝ}, 0 ≤ κ → κ < demkoMossSmithRate c_lo c_hi →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ c_lo ∧
        (Real.cosh κ - 1) * (c_hi - c_lo) ≤ 2 * (c_lo - δ) := by
  let u := Real.sqrt c_hi
  let v := Real.sqrt c_lo
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hc_lo
  have hc_hi : 0 < c_hi := hc_lo.trans hlt
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hc_hi
  have huv_lt : v < u := Real.sqrt_lt_sqrt hc_lo.le hlt
  have hsub_pos : 0 < u - v := sub_pos.mpr huv_lt
  have hadd_pos : 0 < u + v := add_pos hu_pos hv_pos
  let q := (u + v) / (u - v)
  have hq_gt1 : 1 < q := by
    dsimp [q]
    rw [one_lt_div hsub_pos]
    linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  have hdms_pos : 0 < demkoMossSmithRate c_lo c_hi := Real.log_pos hq_gt1
  refine ⟨hdms_pos, fun {κ} hκ hκ_lt ↦ ?_⟩
  let e := Real.exp κ
  have he_ge1 : 1 ≤ e := Real.one_le_exp hκ
  have he_pos : 0 < e := Real.exp_pos κ
  have he_lt_q : e < q := by
    have hlog := Real.exp_lt_exp.mpr hκ_lt
    unfold demkoMossSmithRate at hlog
    rwa [Real.exp_log hq_pos] at hlog
  have hcosh_eq : Real.cosh κ = (e + e⁻¹) / 2 := by
    dsimp [e]; rw [Real.cosh_eq, Real.exp_neg]
  have hq_cosh : (q + q⁻¹) / 2 = (c_hi + c_lo) / (c_hi - c_lo) := by
    have hu_sq : u ^ 2 = c_hi := Real.sq_sqrt hc_hi.le
    have hv_sq : v ^ 2 = c_lo := Real.sq_sqrt hc_lo.le
    have hcdiff : c_hi - c_lo ≠ 0 := (sub_pos.mpr hlt).ne'
    dsimp [q]
    field_simp [hsub_pos.ne', hadd_pos.ne', hcdiff]
    nlinarith [hu_sq, hv_sq]
  have hcosh_lt : Real.cosh κ < (c_hi + c_lo) / (c_hi - c_lo) := by
    rw [hcosh_eq, ← hq_cosh]
    have hdiff : (q + q⁻¹) / 2 - (e + e⁻¹) / 2 =
        (q - e) * (q * e - 1) / (2 * q * e) := by
      field_simp [hq_pos.ne', he_pos.ne']
      ring
    have hqe_gt1 : 1 < q * e := by nlinarith
    have hpos_rhs : 0 < (q - e) * (q * e - 1) / (2 * q * e) :=
      div_pos (mul_pos (sub_pos.mpr he_lt_q) (sub_pos.mpr hqe_gt1)) (by positivity)
    linarith
  have hprod_lt : (Real.cosh κ - 1) * (c_hi - c_lo) < 2 * c_lo := by
    have hcdiff_pos : 0 < c_hi - c_lo := sub_pos.mpr hlt
    have h1 : Real.cosh κ * (c_hi - c_lo) < c_hi + c_lo :=
      (lt_div_iff₀ hcdiff_pos).mp hcosh_lt
    linarith
  let δ := ((Real.cosh κ + 1) / 2) * c_lo - ((Real.cosh κ - 1) / 2) * c_hi
  refine ⟨δ, by dsimp [δ]; linarith, ?_, by dsimp [δ]; linarith⟩
  have hnn : 0 ≤ (Real.cosh κ - 1) * (c_hi - c_lo) :=
    mul_nonneg (cosh_sub_one_nonneg_sntct κ) (sub_pos.mpr hlt).le
  dsimp [δ]
  linarith

private lemma cosh_sub_one_le_sq_div_sntct {t : ℝ} (ht : |t| < 1) :
    Real.cosh t - 1 ≤ t ^ 2 / (1 - t ^ 2) := by
  have habs := abs_lt.mp ht
  have h1m : 0 < 1 - t := by linarith
  have h1p : 0 < 1 + t := by linarith
  have h1sq : 0 < 1 - t ^ 2 := by nlinarith
  have hexp_pos_bound : Real.exp t ≤ 1 / (1 - t) := by
    have hle := Real.add_one_le_exp (-t)
    have h2 : 1 - t ≤ Real.exp (-t) := by linarith
    rw [Real.exp_neg] at h2
    rw [le_div_iff₀ h1m]
    have hepos := Real.exp_pos t
    have hm := mul_le_mul_of_nonneg_left h2 hepos.le
    rwa [mul_inv_cancel₀ hepos.ne'] at hm
  have hexp_neg_bound : Real.exp (-t) ≤ 1 / (1 + t) := by
    have hle := Real.add_one_le_exp t
    have h2 : 1 + t ≤ Real.exp t := by linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ h1p h2
  have hcosh_sum : 2 * Real.cosh t ≤ 1 / (1 - t) + 1 / (1 + t) := by
    rw [← exp_add_exp_neg_eq_two_cosh_sntct]
    linarith
  have hcomb : 1 / (1 - t) + 1 / (1 + t) = 2 / (1 - t ^ 2) := by
    field_simp [h1m.ne', h1p.ne', h1sq.ne']
    ring
  rw [hcomb] at hcosh_sum
  have hsub : 2 / (1 - t ^ 2) - 2 = 2 * (t ^ 2 / (1 - t ^ 2)) := by
    field_simp [h1sq.ne']
    ring
  linarith

private lemma log_one_add_le_self_sntct {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  rw [Real.log_le_iff_le_exp hpos]
  linarith [Real.add_one_le_exp x]

private def cellInfDistNat (Nc : Fin 4 → ℕ) (i j : Site4D Nc × CellNonTreeIdx) : ℕ :=
  Finset.univ.sup fun μ : Fin 4 ↦ cyclicCoordDist (Nc μ) (i.1 μ).val (j.1 μ).val

private lemma cellInfDist_eq_natCast_sntct (Nc : Fin 4 → ℕ)
    (i j : Site4D Nc × CellNonTreeIdx) :
    cellInfDist Nc i j = (cellInfDistNat Nc i j : ℝ) := rfl

private lemma cellInfDistNat_props_sntct {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    (∀ i : Site4D Nc × CellNonTreeIdx, cellInfDistNat Nc i i = 0) ∧
    (∀ i j : Site4D Nc × CellNonTreeIdx,
      cellInfDistNat Nc i j = cellInfDistNat Nc j i) ∧
    (∀ i j k : Site4D Nc × CellNonTreeIdx,
      cellInfDistNat Nc i k ≤ cellInfDistNat Nc i j + cellInfDistNat Nc j k) := by
  obtain ⟨h0, hsym, htri⟩ := cellInfDist_pseudometric (Nc := Nc)
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · exact Nat.cast_injective (R := ℝ) (by simpa [cellInfDist_eq_natCast_sntct] using h0 i)
  · exact Nat.cast_injective (R := ℝ) (by simpa [cellInfDist_eq_natCast_sntct] using hsym i j)
  · exact Nat.cast_le (α := ℝ).mp (by
      rw [Nat.cast_add]
      simpa [cellInfDist_eq_natCast_sntct] using htri i j k)

private lemma nonTreeHessMat_symm_sntct {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (a : ℝ) (i j : Site4D Nc × CellNonTreeIdx) :
    nonTreeHessMat Nc a i j = nonTreeHessMat Nc a j i := by
  have h := (nonTreeHessMat_isHermitian Nc a).apply j i
  rwa [star_trivial] at h

private lemma quadFormMat_smul_sntct {I : Type*} [Fintype I]
    (c : ℝ) (M : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat (c • M) v = c * quadFormMat M v := by
  unfold quadFormMat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.smul_apply]; ring

/-- **SNTCT1d (`legacy_nonTreeHessMat_parity_decay`):**
    Even with the unmodified legacy constants `(nonTreeCoercivityConst 8, nonTreeUpperConst 8)`
    (`1 / 46208` and `6272`), the `(-1)^n` parity theorem yields explicit decay rate `1 / 15000`,
    exceeding `150000000 * nonTreeCTRate 8` (`> 1.5 × 10⁸ ×` faster). -/
theorem legacy_nonTreeHessMat_parity_decay
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {β : ℝ} (hβ : 0 < β) :
    150000000 * nonTreeCTRate 8 < (1 / 15000 : ℝ) ∧
    ∀ i j : Site4D Nc × CellNonTreeIdx,
      |((β • nonTreeHessMat Nc 8)⁻¹) i j| ≤
        (184832 / β) * Real.exp (-(1 / 15000 : ℝ) * cellInfDist Nc i j) := by
  have hc8 : nonTreeCoercivityConst 8 = 1 / 46208 := by
    unfold nonTreeCoercivityConst; norm_num
  have hu8 : nonTreeUpperConst 8 = 6272 := by
    unfold nonTreeUpperConst; norm_num
  have hcap8 : nonTreeOffDiagCap 8 = 3969 * 6272 := by
    unfold nonTreeOffDiagCap; rw [hu8]
  have hrate_le : nonTreeCTRate 8 ≤ (1 / 46208 : ℝ) / (2 * (3969 * 6272)) := by
    unfold nonTreeCTRate
    rw [hc8, hcap8]
    exact log_one_add_le_self_sntct (by norm_num)
  refine ⟨by linarith [hrate_le], fun i j ↦ ?_⟩
  obtain ⟨hd0, hdsym, hdtri⟩ := cellInfDistNat_props_sntct (Nc := Nc)
  let Q := β • nonTreeHessMat Nc 8
  have hQ_sym : ∀ p q, Q p q = Q q p := fun p q ↦ by
    simp [Q, nonTreeHessMat_symm_sntct 8 p q]
  have hspec := fun v ↦ nonTreeHessMat_spectral_bounds (Nc := Nc) (a := 8) (by norm_num) v
  have hco : ∀ v, (β * (1 / 46208 : ℝ)) * (∑ k, (v k) ^ 2) ≤ quadFormMat Q v := fun v ↦ by
    dsimp [Q]; rw [quadFormMat_smul_sntct, mul_assoc, ← hc8]
    exact mul_le_mul_of_nonneg_left (hspec v).1 hβ.le
  have hub : ∀ v, quadFormMat Q v ≤ (β * 6272) * (∑ k, (v k) ^ 2) := fun v ↦ by
    dsimp [Q]; rw [quadFormMat_smul_sntct, mul_assoc, ← hu8]
    exact mul_le_mul_of_nonneg_left (hspec v).2 hβ.le
  have hrange : ∀ p q, 1 < cellInfDistNat Nc p q → Q p q = 0 := fun p q hgt ↦ by
    have hgt_r : 1 < cellInfDist Nc p q := by
      rw [cellInfDist_eq_natCast_sntct]; exact_mod_cast hgt
    simp [Q, nonTreeHessMat_range_one 8 p q hgt_r]
  have hcosh_le := cosh_sub_one_le_sq_div_sntct (t := (1 / 15000 : ℝ)) (by norm_num)
  have hcond : (Real.cosh (1 / 15000 : ℝ) - 1) * (β * 6272 - β * (1 / 46208)) ≤
      2 * (β * (1 / 46208) - β / 184832) := by
    have h1 : (Real.cosh (1 / 15000 : ℝ) - 1) * (6272 - (1 / 46208 : ℝ)) ≤
        2 * ((1 / 46208 : ℝ) - 1 / 184832) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
    linarith
  obtain ⟨_, hdec⟩ := symm_natDist_range_one_inv_exp_decay
    (cellInfDistNat Nc) hd0 hdsym hdtri Q hQ_sym
    (c_lo := β * (1 / 46208)) (c_hi := β * 6272) (δ := β / 184832) (κ := 1 / 15000)
    (by positivity) (by positivity) (by linarith) (by norm_num)
    hco hub hrange hcond
  have hinv_eq : (1 : ℝ) / (β / 184832) = 184832 / β := by field_simp [hβ.ne']
  simpa [hinv_eq, cellInfDist_eq_natCast_sntct] using hdec i j

/-! ## Explicit Cell Indexing Helpers (`bool4Equiv` and `pqFin6Equiv`) -/

private def bool4Equiv : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) where
  toFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  invFun ξ := (ξ 0, ξ 1, ξ 2, ξ 3)
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ξ ↦ by
    funext i
    fin_cases i <;> rfl

private lemma sum_bool4_sntct {α : Type*} [AddCommMonoid α]
    (f : (Fin 4 → Bool) → α) :
    (∑ ξ : Fin 4 → Bool, f ξ) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, f ![b0, b1, b2, b3] := by
  rw [← Equiv.sum_comp bool4Equiv f]
  simp only [Fintype.sum_prod_type]
  rfl

private def pqFin6To (k : Fin 6) : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
  match k with
  | ⟨0, _⟩ => ⟨(0, 1), by decide⟩
  | ⟨1, _⟩ => ⟨(0, 2), by decide⟩
  | ⟨2, _⟩ => ⟨(0, 3), by decide⟩
  | ⟨3, _⟩ => ⟨(1, 2), by decide⟩
  | ⟨4, _⟩ => ⟨(1, 3), by decide⟩
  | ⟨5, _⟩ => ⟨(2, 3), by decide⟩

private def pqFin6Inv (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) : Fin 6 :=
  if pq.1.1 = 0 then
    if pq.1.2 = 1 then 0 else if pq.1.2 = 2 then 1 else 2
  else if pq.1.1 = 1 then
    if pq.1.2 = 2 then 3 else 4
  else 5

private def pqFin6Equiv : Fin 6 ≃ { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } where
  toFun := pqFin6To
  invFun := pqFin6Inv
  left_inv := fun k ↦ by
    fin_cases k <;> rfl
  right_inv := fun ⟨⟨μ, ν⟩, h⟩ ↦ by
    fin_cases μ <;> fin_cases ν <;>
      first | rfl | exact absurd h (by decide)

private lemma sum_pq6_sntct {α : Type*} [AddCommMonoid α]
    (f : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → α) :
    (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f pq) =
      f ⟨(0, 1), by decide⟩ + f ⟨(0, 2), by decide⟩ + f ⟨(0, 3), by decide⟩ +
        f ⟨(1, 2), by decide⟩ + f ⟨(1, 3), by decide⟩ + f ⟨(2, 3), by decide⟩ := by
  rw [← Equiv.sum_comp pqFin6Equiv f]
  simp only [Fin.sum_univ_six]
  ac_rfl

private lemma sum_shiftSite4D_eq_sntct {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (g : Site4D N → ℝ) (ν : Fin 4) :
    (∑ y : Site4D N, g (shiftSite4D y ν)) = ∑ y : Site4D N, g y := by
  refine Fintype.sum_equiv (Equiv.addRight (Pi.single ν 1 : Site4D N)) _ _ fun y ↦ ?_
  have hs : shiftSite4D y ν = y + (Pi.single ν 1 : Site4D N) := by
    funext ρ
    by_cases h : ρ = ν
    · subst h; simp [shiftSite4D]
    · unfold shiftSite4D
      rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  rw [hs]
  rfl

private lemma sq_sum_le_card_mul_sum_sq_sntct {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    set S1 := ∑ i ∈ t, f i
    set S2 := ∑ i ∈ t, (f i) ^ 2
    have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdiff : 0 ≤ (t.card : ℝ) * (f a) ^ 2 - 2 * f a * S1 + S2 := by
      rcases Nat.eq_zero_or_pos t.card with hc0 | hc_pos
      · have ht_emp : t = ∅ := Finset.card_eq_zero.mp hc0
        subst ht_emp
        simp [S1, S2]
      · have hc_r : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr hc_pos
        have hmul : 0 ≤ (t.card : ℝ) *
            ((t.card : ℝ) * (f a) ^ 2 - 2 * f a * S1 + S2) := by
          have hsq : 0 ≤ ((t.card : ℝ) * f a - S1) ^ 2 := sq_nonneg _
          linarith [ih, hsq]
        nlinarith
    linarith

/-! ## Section 2 (`SNTCT2`): Sharp Sparse `24 + 25 a` Upper Bound and `≥ 12` Mode Witness -/

/-- **SNTCT2a (`plaqCurl_sum_sq_le_24`):**
    On every four-dimensional torus `Nf` and every normed space `E`,
    `∑ p, ‖linPlaqCurl A p‖ ^ 2 ≤ 24 * ∑ e, ‖A e‖ ^ 2` (`128×` tighter than `3072`). -/
theorem plaqCurl_sum_sq_le_24 {E : Type*} [SeminormedAddCommGroup E]
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (A : Link4D Nf → E) :
    (∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2) ≤
      24 * (∑ e : Link4D Nf, ‖A e‖ ^ 2) := by
  have hpt : ∀ (y : Site4D Nf) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      ‖linPlaqCurl A (y, pq)‖ ^ 2 ≤
        4 * (‖A (y, pq.1.1)‖ ^ 2 + ‖A (shiftSite4D y pq.1.1, pq.1.2)‖ ^ 2 +
          ‖A (shiftSite4D y pq.1.2, pq.1.1)‖ ^ 2 + ‖A (y, pq.1.2)‖ ^ 2) := by
    intro y pq
    let v1 := A (y, pq.1.1)
    let v2 := A (shiftSite4D y pq.1.1, pq.1.2)
    let v3 := A (shiftSite4D y pq.1.2, pq.1.1)
    let v4 := A (y, pq.1.2)
    have hn : ‖linPlaqCurl A (y, pq)‖ ≤ ‖v1‖ + ‖v2‖ + ‖v3‖ + ‖v4‖ := by
      unfold linPlaqCurl
      dsimp only
      have h1 := norm_sub_le (v1 + v2 - v3) v4
      have h2 := norm_sub_le (v1 + v2) v3
      have h3 := norm_add_le v1 v2
      linarith
    have hsq1 : ‖linPlaqCurl A (y, pq)‖ ^ 2 ≤ (‖v1‖ + ‖v2‖ + ‖v3‖ + ‖v4‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖v1‖ - ‖v2‖), sq_nonneg (‖v1‖ - ‖v3‖),
      sq_nonneg (‖v1‖ - ‖v4‖), sq_nonneg (‖v2‖ - ‖v3‖),
      sq_nonneg (‖v2‖ - ‖v4‖), sq_nonneg (‖v3‖ - ‖v4‖)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ y : Site4D Nf, ‖linPlaqCurl A (y, pq)‖ ^ 2)
      ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ y : Site4D Nf, 4 * (‖A (y, pq.1.1)‖ ^ 2 +
            ‖A (shiftSite4D y pq.1.1, pq.1.2)‖ ^ 2 +
            ‖A (shiftSite4D y pq.1.2, pq.1.1)‖ ^ 2 + ‖A (y, pq.1.2)‖ ^ 2) :=
        Finset.sum_le_sum fun pq _ ↦ Finset.sum_le_sum fun y _ ↦ hpt y pq
    _ = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          8 * ((∑ y : Site4D Nf, ‖A (y, pq.1.1)‖ ^ 2) +
            (∑ y : Site4D Nf, ‖A (y, pq.1.2)‖ ^ 2)) := by
        refine Finset.sum_congr rfl fun pq _ ↦ ?_
        simp only [← Finset.mul_sum, Finset.sum_add_distrib,
          sum_shiftSite4D_eq_sntct (fun y ↦ ‖A (y, pq.1.2)‖ ^ 2) pq.1.1,
          sum_shiftSite4D_eq_sntct (fun y ↦ ‖A (y, pq.1.1)‖ ^ 2) pq.1.2]
        ring
    _ = 24 * (∑ e : Link4D Nf, ‖A e‖ ^ 2) := by
        rw [sum_pq6_sntct, Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_four]
        ring

private def cellEnergySq_sntct {Nc : Fin 4 → ℕ}
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) : ℝ :=
  ∑ ξ : Fin 4 → Bool, ∑ ρ : Fin 4, (cellVal φ x ξ ρ) ^ 2

private lemma cellEnergySq_sum_eq_sntct {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    (∑ x : Site4D Nc, cellEnergySq_sntct φ x) =
      ∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold cellEnergySq_sntct
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : (Fin 4 → Bool) × Fin 4 ↦ isCellTreeLink p = false)]
  have htr0 : (∑ p ∈ Finset.univ.filter
      (fun p : (Fin 4 → Bool) × Fin 4 ↦ ¬ isCellTreeLink p = false),
        (cellVal φ x p.1 p.2) ^ 2) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      have hn := (Finset.mem_filter.mp hp).2
      unfold cellVal
      rw [dite_eq_right hn, zero_pow two_ne_zero]
  rw [htr0, add_zero]
  refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : CellNonTreeIdx))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun k _ ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Subtype.ext rfl⟩)
    (fun p hp ↦ ?_)
  have hf := (Finset.mem_filter.mp hp).2
  unfold cellVal
  rw [dite_eq_left hf]

private lemma cellVal_zero_parity_eq_zero_sntct {Nc : Fin 4 → ℕ}
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (y : Site4D Nc) (ρ : Fin 4) :
    cellVal φ y (fun _ ↦ false) ρ = 0 := by
  have ht : isCellTreeLink (fun _ ↦ false, ρ) = true := by
    fin_cases ρ <;> decide
  unfold cellVal
  have hnot : ¬ (isCellTreeLink (fun _ ↦ false, ρ) = false) := by rw [ht]; decide
  exact dite_eq_right hnot

private lemma sum_faceOffsets_pair_eq_sntct (μ : Fin 4) (g : (Fin 4 → Bool) → ℝ) :
    (∑ η ∈ faceOffsets4D μ, (g η + g (Function.update η μ true))) =
      ∑ ξ : Fin 4 → Bool, g ξ := by
  rw [Finset.sum_add_distrib]
  unfold faceOffsets4D
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ξ : Fin 4 → Bool ↦ ξ μ = false)]
  congr 1
  refine Finset.sum_bij (fun η _ ↦ Function.update η μ true)
    (fun η _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun η₁ h₁ η₂ h₂ heq ↦ ?_)
    (fun ξ hξ ↦ ⟨Function.update ξ μ false,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩)
    (fun _ _ ↦ rfl)
  · have hf1 := (Finset.mem_filter.mp h₁).2
    have hf2 := (Finset.mem_filter.mp h₂).2
    funext ρ
    by_cases hρ : ρ = μ
    · subst hρ; exact hf1.trans hf2.symm
    · have h := congrFun heq ρ
      simpa [hρ] using h
  · have ht : ξ μ = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hξ).2
    funext ρ
    by_cases hρ : ρ = μ
    · subst hρ; simp [ht]
    · simp [hρ]

private lemma card_faceOffsets_true_eq_sntct (μ ρ : Fin 4) :
    ((faceOffsets4D μ).filter (fun η ↦ η ρ = true)).card =
      if ρ = μ then 0 else 4 := by
  fin_cases μ <;> fin_cases ρ <;> decide

private lemma sum_cond_slice_le_sntct {Nc : Fin 4 → ℕ}
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (y : Site4D Nc) (μ ρ : Fin 4)
    (ζ : (Fin 4 → Bool) → (Fin 4 → Bool)) :
    (∑ η ∈ faceOffsets4D μ, (bif η ρ then cellVal φ y (ζ η) ρ else (0 : ℝ)) ^ 2) ≤
      (if ρ = μ then (0 : ℝ) else 4) * (∑ ξ : Fin 4 → Bool, (cellVal φ y ξ ρ) ^ 2) := by
  let E := ∑ ξ : Fin 4 → Bool, (cellVal φ y ξ ρ) ^ 2
  have hpt : ∀ η ∈ faceOffsets4D μ,
      (bif η ρ then cellVal φ y (ζ η) ρ else (0 : ℝ)) ^ 2 ≤
        if η ρ = true then E else (0 : ℝ) := fun η _ ↦ by
    cases h : η ρ
    · simp
    · simp only [Bool.cond_true, ↓reduceIte]
      exact Finset.single_le_sum (f := fun ξ ↦ (cellVal φ y ξ ρ) ^ 2)
        (fun ξ _ ↦ sq_nonneg (cellVal φ y ξ ρ)) (Finset.mem_univ (ζ η))
  calc (∑ η ∈ faceOffsets4D μ, (bif η ρ then cellVal φ y (ζ η) ρ else (0 : ℝ)) ^ 2)
      ≤ ∑ η ∈ faceOffsets4D μ, (if η ρ = true then E else (0 : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (((faceOffsets4D μ).filter (fun η ↦ η ρ = true)).card : ℝ) * E := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = (if ρ = μ then (0 : ℝ) else 4) * E := by
        rw [card_faceOffsets_true_eq_sntct μ ρ]
        split_ifs <;> norm_num

/-- **SNTCT2b (`stapledAvg_sum_sq_le_25_nonTree`):**
    On every coarse torus `Nc`, tree-gauge vanishing at `dblSite4D` (`a1 = b1 = 0`) and distinct
    transverse permutation steps yield `∑ ℓ, (cellStapledAvg φ ℓ) ^ 2 ≤ 25 * ∑ i, (φ i) ^ 2`
    (`16×` tighter than `400`). -/
theorem stapledAvg_sum_sq_le_25_nonTree
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    (∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ) ^ 2) ≤
      25 * (∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hcard_face : ∀ μ : Fin 4, (faceOffsets4D μ).card = 8 := fun μ ↦ by
    fin_cases μ <;> decide
  let E := fun (y : Site4D Nc) (ρ : Fin 4) ↦ ∑ ξ : Fin 4 → Bool, (cellVal φ y ξ ρ) ^ 2
  have hE_nn : ∀ y ρ, 0 ≤ E y ρ := fun y ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpath8 : ∀ (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      (cellStapledPath φ (x, μ) η σ) ^ 2 ≤
        8 * ((bif η (σ 1) then cellVal φ x (fwdMask1 η σ) (σ 1) else 0) ^ 2 +
          (bif η (σ 2) then cellVal φ x (fwdMask2 η σ) (σ 2) else 0) ^ 2 +
          (bif η (σ 3) then cellVal φ x (fwdMask3 η σ) (σ 3) else 0) ^ 2 +
          (cellVal φ x η μ) ^ 2 + (cellVal φ x (Function.update η μ true) μ) ^ 2 +
          (bif η (σ 1) then cellVal φ (shiftSite4D x μ) (fwdMask1 η σ) (σ 1) else 0) ^ 2 +
          (bif η (σ 2) then cellVal φ (shiftSite4D x μ) (fwdMask2 η σ) (σ 2) else 0) ^ 2 +
          (bif η (σ 3) then cellVal φ (shiftSite4D x μ) (fwdMask3 η σ) (σ 3) else 0) ^ 2) := by
    intro x μ η σ
    let a2 := bif η (σ 1) then cellVal φ x (fwdMask1 η σ) (σ 1) else 0
    let a3 := bif η (σ 2) then cellVal φ x (fwdMask2 η σ) (σ 2) else 0
    let a4 := bif η (σ 3) then cellVal φ x (fwdMask3 η σ) (σ 3) else 0
    let a5 := cellVal φ x η μ
    let a6 := cellVal φ x (Function.update η μ true) μ
    let b2 := bif η (σ 1) then cellVal φ (shiftSite4D x μ) (fwdMask1 η σ) (σ 1) else 0
    let b3 := bif η (σ 2) then cellVal φ (shiftSite4D x μ) (fwdMask2 η σ) (σ 2) else 0
    let b4 := bif η (σ 3) then cellVal φ (shiftSite4D x μ) (fwdMask3 η σ) (σ 3) else 0
    have hp_eq : cellStapledPath φ (x, μ) η σ =
        (a2 + a3 + a4) + (a5 + a6) - (b2 + b3 + b4) := by
      unfold cellStapledPath cellFwdTrans
      simp only [cellVal_zero_parity_eq_zero_sntct, Bool.cond_self, zero_add]
      rfl
    rw [hp_eq]
    have hsum0 : 0 ≤ (a2 - a3) ^ 2 + (a2 - a4) ^ 2 + (a2 - a5) ^ 2 + (a2 - a6) ^ 2 +
        (a2 + b2) ^ 2 + (a2 + b3) ^ 2 + (a2 + b4) ^ 2 +
        (a3 - a4) ^ 2 + (a3 - a5) ^ 2 + (a3 - a6) ^ 2 +
        (a3 + b2) ^ 2 + (a3 + b3) ^ 2 + (a3 + b4) ^ 2 +
        (a4 - a5) ^ 2 + (a4 - a6) ^ 2 + (a4 + b2) ^ 2 + (a4 + b3) ^ 2 + (a4 + b4) ^ 2 +
        (a5 - a6) ^ 2 + (a5 + b2) ^ 2 + (a5 + b3) ^ 2 + (a5 + b4) ^ 2 +
        (a6 + b2) ^ 2 + (a6 + b3) ^ 2 + (a6 + b4) ^ 2 +
        (b2 - b3) ^ 2 + (b2 - b4) ^ 2 + (b3 - b4) ^ 2 := by positivity
    linarith
  have h3_distinct : ∀ (y : Site4D Nc) (μ : Fin 4) (σ : Equiv.Perm (Fin 4)),
      (if σ 1 = μ then (0 : ℝ) else 4) * E y (σ 1) +
        (if σ 2 = μ then (0 : ℝ) else 4) * E y (σ 2) +
        (if σ 3 = μ then (0 : ℝ) else 4) * E y (σ 3) ≤
      ∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 4) * E y ρ := fun y μ σ ↦ by
    let f : Fin 4 → ℝ := fun ρ ↦ (if ρ = μ then (0 : ℝ) else 4) * E y ρ
    have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ ↦ by
      dsimp [f]; split_ifs <;> positivity
    have h12 : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have h13 : σ 1 ≠ σ 3 := fun h ↦ absurd (σ.injective h) (by decide)
    have h23 : σ 2 ≠ σ 3 := fun h ↦ absurd (σ.injective h) (by decide)
    have hsub : ({σ 1, σ 2, σ 3} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum3 : ∑ ρ ∈ ({σ 1, σ 2, σ 3} : Finset (Fin 4)), f ρ =
        f (σ 1) + f (σ 2) + f (σ 3) := by
      have hnot1 : σ 1 ∉ ({σ 2, σ 3} : Finset (Fin 4)) := by simp [h12, h13]
      rw [Finset.sum_insert hnot1, Finset.sum_pair h23, add_assoc]
    calc f (σ 1) + f (σ 2) + f (σ 3)
        = ∑ ρ ∈ ({σ 1, σ 2, σ 3} : Finset (Fin 4)), f ρ := hsum3.symm
      _ ≤ ∑ ρ : Fin 4, f ρ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ ↦ hf_nn ρ
  have havg_bound : ∀ (x : Site4D Nc) (μ : Fin 4),
      (cellStapledAvg φ (x, μ)) ^ 2 ≤
        E x μ + 4 * (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 1) * E x ρ) +
          4 * (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 1) * E (shiftSite4D x μ) ρ) := by
    intro x μ
    let prodSet := (faceOffsets4D μ) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4)))
    have hcard_prod : (prodSet.card : ℝ) = 192 := by
      rw [Finset.card_product, hcard_face μ, Finset.card_univ, hcard_perm]
      norm_num
    have hrewrite : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          cellStapledPath φ (x, μ) η σ) =
        ∑ p ∈ prodSet, cellStapledPath φ (x, μ) p.1 p.2 :=
      (Finset.sum_product (faceOffsets4D μ) Finset.univ
        (fun p ↦ cellStapledPath φ (x, μ) p.1 p.2)).symm
    have hcs := sq_sum_le_card_mul_sum_sq_sntct prodSet
      (fun p ↦ cellStapledPath φ (x, μ) p.1 p.2)
    have hprod2 : (∑ p ∈ prodSet, (cellStapledPath φ (x, μ) p.1 p.2) ^ 2) =
        ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (cellStapledPath φ (x, μ) η σ) ^ 2 :=
      Finset.sum_product (faceOffsets4D μ) Finset.univ
        (fun p ↦ (cellStapledPath φ (x, μ) p.1 p.2) ^ 2)
    rw [hcard_prod, ← hrewrite, hprod2] at hcs
    have havg_jensen : (cellStapledAvg φ (x, μ)) ^ 2 ≤
        (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (cellStapledPath φ (x, μ) η σ) ^ 2 := by
      unfold cellStapledAvg
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ (1 / 192 : ℝ) ^ 2)]
    have hsigma_sum : ∀ σ : Equiv.Perm (Fin 4),
        (∑ η ∈ faceOffsets4D μ, (cellStapledPath φ (x, μ) η σ) ^ 2) ≤
          8 * (E x μ +
            (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 4) * E x ρ) +
            (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 4) * E (shiftSite4D x μ) ρ)) := by
      intro σ
      have hs1 := Finset.sum_le_sum fun η (_ : η ∈ faceOffsets4D μ) ↦ hpath8 x μ η σ
      simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hs1
      have hlong : (∑ η ∈ faceOffsets4D μ, (cellVal φ x η μ) ^ 2) +
          (∑ η ∈ faceOffsets4D μ, (cellVal φ x (Function.update η μ true) μ) ^ 2) = E x μ := by
        rw [← Finset.sum_add_distrib]
        exact sum_faceOffsets_pair_eq_sntct μ (fun ξ ↦ (cellVal φ x ξ μ) ^ 2)
      have ha2 := sum_cond_slice_le_sntct φ x μ (σ 1) (fun η ↦ fwdMask1 η σ)
      have ha3 := sum_cond_slice_le_sntct φ x μ (σ 2) (fun η ↦ fwdMask2 η σ)
      have ha4 := sum_cond_slice_le_sntct φ x μ (σ 3) (fun η ↦ fwdMask3 η σ)
      have hb2 := sum_cond_slice_le_sntct φ (shiftSite4D x μ) μ (σ 1) (fun η ↦ fwdMask1 η σ)
      have hb3 := sum_cond_slice_le_sntct φ (shiftSite4D x μ) μ (σ 2) (fun η ↦ fwdMask2 η σ)
      have hb4 := sum_cond_slice_le_sntct φ (shiftSite4D x μ) μ (σ 3) (fun η ↦ fwdMask3 η σ)
      have hd_x := h3_distinct x μ σ
      have hd_s := h3_distinct (shiftSite4D x μ) μ σ
      linarith
    have htot : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (cellStapledPath φ (x, μ) η σ) ^ 2) ≤
        192 * (E x μ +
          (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 4) * E x ρ) +
          (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 4) * E (shiftSite4D x μ) ρ)) := by
      rw [Finset.sum_comm]
      calc (∑ σ : Equiv.Perm (Fin 4), ∑ η ∈ faceOffsets4D μ,
              (cellStapledPath φ (x, μ) η σ) ^ 2)
          ≤ ∑ _σ : Equiv.Perm (Fin 4),
              8 * (E x μ +
                (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 4) * E x ρ) +
                (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 4) * E (shiftSite4D x μ) ρ)) :=
            Finset.sum_le_sum fun σ _ ↦ hsigma_sum σ
        _ = 192 * (E x μ +
              (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 4) * E x ρ) +
              (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 4) * E (shiftSite4D x μ) ρ)) := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_perm, nsmul_eq_mul]
            ring
    have hrew_4 : ∀ y : Site4D Nc,
        (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 4) * E y ρ) =
          4 * (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 1) * E y ρ) := fun y ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      split_ifs <;> ring
    rw [hrew_4 x, hrew_4 (shiftSite4D x μ)] at htot
    linarith
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← cellEnergySq_sum_eq_sntct φ]
  calc (∑ μ : Fin 4, ∑ x : Site4D Nc, (cellStapledAvg φ (x, μ)) ^ 2)
      ≤ ∑ μ : Fin 4, ∑ x : Site4D Nc,
          (E x μ + 4 * (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 1) * E x ρ) +
            4 * (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 1) * E (shiftSite4D x μ) ρ)) :=
        Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun x _ ↦ havg_bound x μ
    _ = ∑ μ : Fin 4,
          ((∑ x : Site4D Nc, E x μ) +
            8 * (∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 1) * (∑ x : Site4D Nc, E x ρ))) := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        have hsh : (∑ x : Site4D Nc,
              ∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 1) * E (shiftSite4D x μ) ρ) =
            ∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 1) * (∑ x : Site4D Nc, E x ρ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [← Finset.mul_sum, sum_shiftSite4D_eq_sntct (fun x ↦ E x ρ) μ]
        have hunsh : (∑ x : Site4D Nc,
              ∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 1) * E x ρ) =
            ∑ ρ : Fin 4, (if ρ = μ then (0 : ℝ) else 1) * (∑ x : Site4D Nc, E x ρ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ρ _ ↦ (Finset.mul_sum _ _ _).symm
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsh, hunsh]
        ring
    _ = 25 * (∑ x : Site4D Nc, cellEnergySq_sntct φ x) := by
        have hcell_eq : (∑ x : Site4D Nc, cellEnergySq_sntct φ x) =
            ∑ ρ : Fin 4, ∑ x : Site4D Nc, E x ρ := by
          unfold cellEnergySq_sntct
          rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm]
          exact Finset.sum_comm
        rw [hcell_eq]
        simp only [Fin.sum_univ_four]
        norm_num
        ring

/-- Sharp `Nc`-independent quadratic upper bound `24 + 25 * a` (`= 224` at `a = 8` vs `6272`). -/
def sharpNonTreeUpperConst (a : ℝ) : ℝ :=
  24 + 25 * a

/-- **SNTCT2c (`quadFormMat_nonTreeHessMat_le_sharpUpper`):**
    `quadFormMat (nonTreeHessMat Nc a) φ ≤ sharpNonTreeUpperConst a * ∑ i, (φ i) ^ 2`
    for all `a ≥ 0` and every four-dimensional torus `Nc`. -/
theorem quadFormMat_nonTreeHessMat_le_sharpUpper
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 ≤ a)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    quadFormMat (nonTreeHessMat Nc a) φ ≤
      sharpNonTreeUpperConst a * (∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2) := by
  let Nf : Fin 4 → ℕ := fun μ ↦ 2 * Nc μ
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  have instNf : ∀ μ : Fin 4, NeZero (Nf μ) := fun μ ↦
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩
  let W : NonTreeLink4D Nc Nf → ℝ := φ ∘ (nonTreeCellEquiv hNf).symm
  have hW_comp : W ∘ nonTreeCellEquiv hNf = φ := by
    funext i; dsimp [W]; simp
  have hW_norm : (∑ e : Link4D Nf, ‖extendTreeZero W e‖ ^ 2) =
      ∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2 := by
    rw [sum_norm_sq_extendTreeZero W]
    have hcomp := Equiv.sum_comp (nonTreeCellEquiv hNf) (fun w ↦ ‖W w‖ ^ 2)
    rw [← hcomp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : W (nonTreeCellEquiv hNf i) = φ i := congrFun hW_comp i
    rw [hi, Real.norm_eq_abs, sq_abs]
  have hp_le := @plaqCurl_sum_sq_le_24 ℝ _ Nf instNf (extendTreeZero W)
  rw [hW_norm] at hp_le
  have hfine := @quadFormMat_nonTreeHessMat_eq_fine Nc Nf _ instNf hNf a W
  rw [hW_comp] at hfine
  have havg_eq : (∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero W) ℓ‖ ^ 2) =
      ∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ) ^ 2 := by
    rw [quadFormMat_nonTreeHessMat_eq a φ] at hfine
    have hP_eq : (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool,
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) =
        ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero W) p‖ ^ 2 := by
      have h0 := @quadFormMat_nonTreeHessMat_eq_fine Nc Nf _ instNf hNf 0 W
      rw [hW_comp, quadFormMat_nonTreeHessMat_eq 0 φ, zero_mul, zero_mul,
        add_zero, add_zero] at h0
      exact h0
    have h1 := @quadFormMat_nonTreeHessMat_eq_fine Nc Nf _ instNf hNf 1 W
    rw [hW_comp, quadFormMat_nonTreeHessMat_eq 1 φ, one_mul, one_mul, hP_eq] at h1
    rw [Fintype.sum_prod_type (fun ℓ : Link4D Nc ↦ (cellStapledAvg φ ℓ) ^ 2)]
    linarith
  have hs_le := stapledAvg_sum_sq_le_25_nonTree φ
  rw [← havg_eq] at hs_le
  have hsa_le := mul_le_mul_of_nonneg_left hs_le ha
  rw [hfine]
  unfold sharpNonTreeUpperConst
  linarith

private def staggeredExitG (ξ : Fin 4 → Bool) (ρ : Fin 4) : ℝ :=
  if ρ = 0 ∧ ξ 0 = true then
    (-1 : ℝ) ^ ((if ξ 1 then 1 else 0) + (if ξ 2 then 1 else 0) + (if ξ 3 then 1 else 0))
  else 0

private def staggeredExitCellMode (Nc : Fin 4 → ℕ) : Site4D Nc × CellNonTreeIdx → ℝ :=
  fun i ↦ staggeredExitG i.2.1.1 i.2.1.2

private lemma cellVal_staggeredExit_eq_sntct {Nc : Fin 4 → ℕ}
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (staggeredExitCellMode Nc) x ξ ρ = staggeredExitG ξ ρ := by
  unfold cellVal staggeredExitCellMode
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]
    have ht : isCellTreeLink (ξ, ρ) = true := Bool.eq_true_of_not_eq_false h
    unfold isCellTreeLink at ht
    have hall := of_decide_eq_true ht
    unfold staggeredExitG
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have hξ0 : ξ 0 = false := hall 0 le_rfl
      simp [hξ0]
    · simp [hρ0]

/-- **SNTCT2d (`exists_mode_quadFormMat_ge_twelve` — TWO-SIDED UPPER MODE WITNESS):**
    On every four-dimensional torus `Nc`, there exists a non-zero mode `φ_hi` whose quadratic form
    satisfies `quadFormMat (nonTreeHessMat Nc a) φ_hi = 12 * ∑ i, (φ_hi i) ^ 2`
    for every `a : ℝ`. -/
theorem exists_mode_quadFormMat_ge_twelve
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∃ φ_hi : Site4D Nc × CellNonTreeIdx → ℝ,
      0 < (∑ i : Site4D Nc × CellNonTreeIdx, (φ_hi i) ^ 2) ∧
      ∀ a : ℝ, quadFormMat (nonTreeHessMat Nc a) φ_hi =
        12 * (∑ i : Site4D Nc × CellNonTreeIdx, (φ_hi i) ^ 2) := by
  refine ⟨staggeredExitCellMode Nc, ?_, fun a ↦ ?_⟩
  · have hsum_eq : (∑ i : Site4D Nc × CellNonTreeIdx, (staggeredExitCellMode Nc i) ^ 2) =
        8 * (Fintype.card (Site4D Nc) : ℝ) := by
      rw [← cellEnergySq_sum_eq_sntct]
      have hcell : ∀ x : Site4D Nc, cellEnergySq_sntct (staggeredExitCellMode Nc) x = 8 :=
        fun x ↦ by
        unfold cellEnergySq_sntct
        simp_rw [cellVal_staggeredExit_eq_sntct, sum_bool4_sntct, Fintype.sum_bool,
          Fin.sum_univ_four]
        norm_num [staggeredExitG]
      simp_rw [hcell, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hcard_pos : 0 < Fintype.card (Site4D Nc) :=
      Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩
    rw [hsum_eq]
    positivity
  · have hsum_eq : (∑ i : Site4D Nc × CellNonTreeIdx, (staggeredExitCellMode Nc i) ^ 2) =
        8 * (Fintype.card (Site4D Nc) : ℝ) := by
      rw [← cellEnergySq_sum_eq_sntct]
      have hcell : ∀ x : Site4D Nc, cellEnergySq_sntct (staggeredExitCellMode Nc) x = 8 :=
        fun x ↦ by
        unfold cellEnergySq_sntct
        simp_rw [cellVal_staggeredExit_eq_sntct, sum_bool4_sntct, Fintype.sum_bool,
          Fin.sum_univ_four]
        norm_num [staggeredExitG]
      simp_rw [hcell, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [quadFormMat_nonTreeHessMat_eq, hsum_eq]
    have hplaq : ∀ x : Site4D Nc,
        (∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl (staggeredExitCellMode Nc) x ξ pq.1.1 pq.1.2) ^ 2) = 96 := fun x ↦ by
      unfold cellPlaqCurl
      simp_rw [cellVal_staggeredExit_eq_sntct, sum_bool4_sntct, Fintype.sum_bool, sum_pq6_sntct]
      norm_num [staggeredExitG, shiftCellParity]
    have havg0 : ∀ (x : Site4D Nc) (μ : Fin 4),
        cellStapledAvg (staggeredExitCellMode Nc) (x, μ) = 0 := fun x μ ↦ by
      unfold cellStapledAvg
      have hfwd_indep : ∀ (y : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
          cellFwdTrans (staggeredExitCellMode Nc) y η σ =
            cellFwdTrans (staggeredExitCellMode Nc) x η σ := fun y η σ ↦ by
        unfold cellFwdTrans
        simp_rw [cellVal_staggeredExit_eq_sntct]
      have hpath_eq : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
          cellStapledPath (staggeredExitCellMode Nc) (x, μ) η σ =
            staggeredExitG η μ + staggeredExitG (Function.update η μ true) μ := fun η _ σ ↦ by
        unfold cellStapledPath
        rw [hfwd_indep (shiftSite4D x μ) η σ, cellVal_staggeredExit_eq_sntct,
          cellVal_staggeredExit_eq_sntct]
        ring
      rw [Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ hpath_eq η hη σ]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      have hlong0 : (∑ η ∈ faceOffsets4D μ,
          (staggeredExitG η μ + staggeredExitG (Function.update η μ true) μ)) = 0 := by
        rw [sum_faceOffsets_pair_eq_sntct μ (fun ξ ↦ staggeredExitG ξ μ), sum_bool4_sntct,
          Fintype.sum_bool]
        fin_cases μ <;> norm_num [staggeredExitG]
      rw [hlong0, mul_zero, mul_zero]
    simp_rw [hplaq, havg0, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-! ## Section 3 (`SNTCT3`): Sharp `(64, 364)` Tree-Gauge Coercivity and `< 3` Toron Witness -/

private lemma shiftSite4D_comm_sntct {N : Fin 4 → ℕ} (y : Site4D N) {μ ν : Fin 4} (hne : μ ≠ ν) :
    shiftSite4D (shiftSite4D y μ) ν = shiftSite4D (shiftSite4D y ν) μ := by
  funext ρ
  unfold shiftSite4D
  by_cases hμ : ρ = μ
  · subst hμ; simp [hne]
  · by_cases hν : ρ = ν
    · subst hν; simp [hμ]
    · simp [hμ, hν]

private lemma norm_linOrientedCurl_eq_sntct {E : Type*} [SeminormedAddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (y : Site4D N) {μ ν : Fin 4} (hne : μ ≠ ν) :
    ‖linOrientedCurl A y μ ν‖ = ‖linPlaqCurl A (plaqOfNe y hne)‖ := by
  unfold plaqOfNe
  split_ifs with h
  · rfl
  · have hneg : linOrientedCurl A y μ ν =
        -linPlaqCurl A (y, ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩) := by
      unfold linOrientedCurl linPlaqCurl; dsimp only; abel
    rw [hneg, norm_neg]

private lemma shiftSite4D_eq_add_single_sntct {N : Fin 4 → ℕ} (y : Site4D N) (ν : Fin 4) :
    shiftSite4D y ν = y + Pi.single ν 1 := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D]
  · unfold shiftSite4D
    rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

private lemma blockSite4D_zero_eq_dbl_sntct {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) :
    blockSite4D (Nf := Nf) x (fun _ ↦ false) = dblSite4D (Nf := Nf) x := by
  funext μ
  unfold blockSite4D fineOffset boolStep
  simp

private lemma shiftSite4D_blockSite4D_of_false_sntct {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) ν =
      blockSite4D (Nf := Nf) x (Function.update ξ ν true) := by
  rw [shiftSite4D_eq_add_single_sntct]
  funext ρ
  unfold blockSite4D fineOffset boolStep
  by_cases h : ρ = ν
  · subst h; simp [hξ]
  · simp [h]

private lemma condStepSite_blockSite4D_of_false_sntct {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool) (hξ : b = true → ξ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) x ξ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ξ ν (b || ξ ν)) := by
  cases b
  · simp [condStepSite]
  · have hf : ξ ν = false := hξ rfl
    simp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_of_false_sntct x hf

private lemma condStepSite_eq_add_single_sntct {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := by
  cases b
  · simp [condStepSite, boolStep]
  · simp [condStepSite, boolStep, shiftSite4D_eq_add_single_sntct]

private lemma condStepSite_four_from_dbl_sntct {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    condStepSite
      (condStepSite
        (condStepSite
          (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2)))
      (σ 3) (η (σ 3)) = blockSite4D (Nf := Nf) x η := by
  simp only [condStepSite_eq_add_single_sntct]
  have hsum : (∑ i : Fin 4, Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
      fineOffset (Nf := Nf) η := by
    rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
    funext ρ
    simp only [Finset.sum_apply, fineOffset]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
    · intro h; exact absurd (Finset.mem_univ ρ) h
  unfold blockSite4D
  rw [← hsum, Fin.sum_univ_four]
  abel

private lemma shift2_dblSite4D_eq_sntct {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [shiftSite4D, Function.update_self, dblSite4D]
    let s : ℕ := (x ν).val + 1
    have hpos_c : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
    have hval_add : (x ν + 1).val = s % Nc ν := by
      rcases eq_or_ne (Nc ν) 1 with h1 | hne1
      · have hx10 : (x ν + 1).val = 0 := by
          have := ZMod.val_lt (x ν + 1); omega
        rw [hx10, h1, Nat.mod_one]
      · have : Fact (1 < Nc ν) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ν + Nc ν * (s / Nc ν) = s := Nat.mod_add_div s (Nc ν)
    have hmul : 2 * (s % Nc ν) + Nf ν * (s / Nc ν) = 2 * (x ν).val + 2 := by
      rw [hNf ν]
      have h2 : 2 * (s % Nc ν) + 2 * Nc ν * (s / Nc ν) =
          2 * (s % Nc ν + Nc ν * (s / Nc ν)) := by ring
      rw [h2, hdiv]
      dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ν))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, hν, dblSite4D]

private lemma blockPlaqFinset_sum_eq_pq_bool_sntct {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) (x : Site4D Nc) :
    (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) =
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ∑ ξ : Fin 4 → Bool, ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pq)‖ ^ 2 := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine (Finset.sum_bij
    (fun (r : (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) _ ↦
      ((blockSite4D (Nf := Nf) x r.1, r.2) : Plaquette4D Nf))
    (fun r _ ↦ by
      unfold blockPlaqFinset
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      have heq : (blockSiteEquiv hNf) (x, r.1) = blockSite4D (Nf := Nf) x r.1 := rfl
      rw [← heq, Equiv.symm_apply_apply])
    (fun r₁ _ r₂ _ h ↦ by
      have h1 : (blockSiteEquiv hNf) (x, r₁.1) = (blockSiteEquiv hNf) (x, r₂.1) :=
        congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have hξ : r₁.1 = r₂.1 :=
        congrArg Prod.snd ((blockSiteEquiv hNf).injective h1)
      exact Prod.ext hξ h2)
    (fun q hq ↦ by
      have hx_eq := (Finset.mem_filter.mp hq).2
      let s := (blockSiteEquiv hNf).symm q.1
      refine ⟨(s.2, q.2), Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · change blockSite4D (Nf := Nf) x s.2 = q.1
        have hs1 : s.1 = x := hx_eq
        rw [← hs1]
        exact (blockSiteEquiv hNf).apply_symm_apply q.1
      · rfl)
    (fun _ _ ↦ rfl)).symm

private lemma intra_step_exact_curl_sntct {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {A : Link4D Nf → E} (htr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), A e = 0)
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ ν : Fin 4}
    (hξμ : ξ μ = false) (hμν : μ < ν)
    (habove : ∀ ρ : Fin 4, ν < ρ → ξ ρ = false) :
    let ξ' := Function.update ξ ν false
    (ξ' μ = false ∧ ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false) ∧
    ‖A (blockSite4D (Nf := Nf) x ξ, μ) - A (blockSite4D (Nf := Nf) x ξ', μ)‖ ≤
      if ξ ν = true then
        ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ', ⟨(μ, ν), hμν⟩)‖
      else 0 := by
  intro ξ'
  have hne_μν : μ ≠ ν := ne_of_lt hμν
  have hξ'μ : ξ' μ = false := by simp [ξ', hne_μν, hξμ]
  have htail' : ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false := by
    intro ρ hνρ
    rcases eq_or_lt_of_le hνρ with rfl | hlt
    · simp [ξ']
    · simp [ξ', ne_of_gt hlt, habove ρ hlt]
  refine ⟨⟨hξ'μ, htail'⟩, ?_⟩
  by_cases hξν : ξ ν = true
  · rw [ite_eq_left hξν]
    have hrail1 : A (blockSite4D (Nf := Nf) x ξ', ν) = 0 :=
      htr _ (mem_treeLinkFinset_of_tail_false x htail')
    have hshift_μ : shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ =
        blockSite4D (Nf := Nf) x (Function.update ξ' μ true) :=
      shiftSite4D_blockSite4D_of_false_sntct x hξ'μ
    have hrail2 : A (shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ, ν) = 0 := by
      rw [hshift_μ]
      refine htr _ (mem_treeLinkFinset_of_tail_false x fun ρ hνρ ↦ ?_)
      have hρμ : ρ ≠ μ := ne_of_gt (lt_of_lt_of_le hμν hνρ)
      simp [hρμ, htail' ρ hνρ]
    have hshift_ν : shiftSite4D (blockSite4D (Nf := Nf) x ξ') ν =
        blockSite4D (Nf := Nf) x ξ := by
      rw [shiftSite4D_blockSite4D_of_false_sntct x (by simp [ξ'])]
      congr 1; funext ρ
      by_cases h : ρ = ν
      · subst h; simp [ξ', hξν]
      · simp [ξ', h]
    have hdiff : A (blockSite4D (Nf := Nf) x ξ, μ) - A (blockSite4D (Nf := Nf) x ξ', μ) =
        -linPlaqCurl A (blockSite4D (Nf := Nf) x ξ', ⟨(μ, ν), hμν⟩) := by
      unfold linPlaqCurl; dsimp only
      rw [hrail1, hrail2, hshift_ν]; abel
    rw [hdiff, norm_neg]
  · rw [ite_eq_right hξν]
    have hξν_f : ξ ν = false := Bool.eq_false_iff.mpr hξν
    have hξ'_eq : ξ' = ξ := by
      funext ρ
      by_cases h : ρ = ν
      · subst h; simp [ξ', hξν_f]
      · simp [ξ', h]
    rw [hξ'_eq, sub_self, norm_zero]

/-- **SNTCT3a (`intraNonTree_sum_sq_le_twelve_intraPlaq`):**
    Inside every coarse cell `x : Site4D Nc`, the `15` tree bonds vanish and the `17` intra-cell
    non-tree bonds (`ξ μ = false`) satisfy
    `∑_{ξ, μ : ξ μ = false} ‖A (blockSite4D x ξ, μ)‖ ^ 2 ≤`
    `12 * ∑_{q ∈ block x} ‖linPlaqCurl A q‖ ^ 2`
    with zero `linStapledAvg` dependence. -/
theorem intraNonTree_sum_sq_le_twelve_intraPlaq
    {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {A : Link4D Nf → E} (htr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), A e = 0)
    (x : Site4D Nc) :
    (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        if ξ μ = false then ‖A (blockSite4D (Nf := Nf) x ξ, μ)‖ ^ 2 else 0) ≤
      12 * (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) := by
  let cSq := fun (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ζ : Fin 4 → Bool) ↦
    ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ζ, pq)‖ ^ 2
  have hcSq_nn : ∀ pq ζ, 0 ≤ cSq pq ζ := fun _ _ ↦ sq_nonneg _
  have hμ3 : ∀ ξ : Fin 4 → Bool,
      (if ξ 3 = false then ‖A (blockSite4D (Nf := Nf) x ξ, 3)‖ ^ 2 else 0) = 0 := fun ξ ↦ by
    by_cases h : ξ 3 = false
    · rw [ite_eq_left h]
      have h0 : A (blockSite4D (Nf := Nf) x ξ, 3) = 0 := by
        refine htr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ ?_)
        fin_cases ρ <;> first | exact absurd hρ (by decide) | exact h
      rw [h0, norm_zero, zero_pow two_ne_zero]
    · exact ite_eq_right h
  have hμ2 : ∀ ξ : Fin 4 → Bool,
      (if ξ 2 = false then ‖A (blockSite4D (Nf := Nf) x ξ, 2)‖ ^ 2 else 0) ≤
        if ξ 2 = false ∧ ξ 3 = true then
          cSq ⟨(2, 3), by decide⟩ (Function.update ξ 3 false)
        else 0 := fun ξ ↦ by
    by_cases h2 : ξ 2 = false
    · rw [ite_eq_left h2]
      obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := intra_step_exact_curl_sntct hNf htr x h2
        (ν := 3) (by decide) (fun _ hρ ↦ by omega)
      let ξ3 := Function.update ξ 3 false
      have htr2 : A (blockSite4D (Nf := Nf) x ξ3, 2) = 0 := by
        refine htr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ ?_)
        fin_cases ρ <;> first | exact absurd hρ (by decide) | exact h3μ | exact h3t 3 le_rfl
      rw [htr2, sub_zero] at hb3
      by_cases h3 : ξ 3 = true
      · rw [ite_eq_left ⟨h2, h3⟩]
        rw [ite_eq_left h3] at hb3
        exact pow_le_pow_left₀ (norm_nonneg _) hb3 2
      · rw [ite_eq_right (fun h ↦ h3 h.2)]
        rw [ite_eq_right h3] at hb3
        have hz : ‖A (blockSite4D (Nf := Nf) x ξ, 2)‖ = 0 :=
          le_antisymm hb3 (norm_nonneg _)
        rw [hz, zero_pow two_ne_zero]
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.1)]
  have hμ1 : ∀ ξ : Fin 4 → Bool,
      (if ξ 1 = false then ‖A (blockSite4D (Nf := Nf) x ξ, 1)‖ ^ 2 else 0) ≤
        2 * (if ξ 1 = false ∧ ξ 3 = true then
              cSq ⟨(1, 3), by decide⟩ (Function.update ξ 3 false) else 0) +
          2 * (if ξ 1 = false ∧ ξ 2 = true then
              cSq ⟨(1, 2), by decide⟩ (Function.update (Function.update ξ 3 false) 2 false)
            else 0) := fun ξ ↦ by
    by_cases h1 : ξ 1 = false
    · rw [ite_eq_left h1]
      obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := intra_step_exact_curl_sntct hNf htr x h1
        (ν := 3) (by decide) (fun _ hρ ↦ by omega)
      let ξ3 := Function.update ξ 3 false
      obtain ⟨⟨h2μ, h2t⟩, hb2⟩ := intra_step_exact_curl_sntct hNf htr x h3μ
        (ν := 2) (by decide) (fun ρ hρ ↦ h3t ρ (by omega))
      let ξ2 := Function.update ξ3 2 false
      have htr1 : A (blockSite4D (Nf := Nf) x ξ2, 1) = 0 := by
        refine htr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ ?_)
        fin_cases ρ <;>
          first | exact absurd hρ (by decide) | exact h2μ | exact h2t _ (by decide)
      have hdec : A (blockSite4D (Nf := Nf) x ξ, 1) =
          (A (blockSite4D (Nf := Nf) x ξ, 1) - A (blockSite4D (Nf := Nf) x ξ3, 1)) +
          (A (blockSite4D (Nf := Nf) x ξ3, 1) - A (blockSite4D (Nf := Nf) x ξ2, 1)) := by
        rw [htr1]; abel
      have hup32 : Function.update ξ 3 false 2 = ξ 2 :=
        Function.update_of_ne (by decide) false ξ
      rw [hup32] at hb2
      let r3 := if ξ 3 = true then
        ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ3, ⟨(1, 3), by decide⟩)‖ else 0
      let r2 := if ξ 2 = true then
        ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ2, ⟨(1, 2), by decide⟩)‖ else 0
      have hn : ‖A (blockSite4D (Nf := Nf) x ξ, 1)‖ ≤ r3 + r2 := by
        rw [hdec]
        dsimp only [r3, r2, ξ2, ξ3]
        exact (norm_add_le _ _).trans (add_le_add hb3 hb2)
      have hsq : ‖A (blockSite4D (Nf := Nf) x ξ, 1)‖ ^ 2 ≤ 2 * r3 ^ 2 + 2 * r2 ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
        nlinarith [sq_nonneg (r3 - r2)]
      have hr3_sq : r3 ^ 2 =
          if ξ 1 = false ∧ ξ 3 = true then cSq ⟨(1, 3), by decide⟩ ξ3 else 0 := by
        by_cases h3 : ξ 3 = true <;> simp [r3, cSq, h1, h3]
      have hr2_sq : r2 ^ 2 =
          if ξ 1 = false ∧ ξ 2 = true then cSq ⟨(1, 2), by decide⟩ ξ2 else 0 := by
        by_cases h2 : ξ 2 = true <;> simp [r2, cSq, h1, h2]
      rw [hr3_sq, hr2_sq] at hsq
      exact hsq
    · simp [h1]
  have hμ0 : ∀ ξ : Fin 4 → Bool,
      (if ξ 0 = false then ‖A (blockSite4D (Nf := Nf) x ξ, 0)‖ ^ 2 else 0) ≤
        3 * (if ξ 0 = false ∧ ξ 3 = true then
              cSq ⟨(0, 3), by decide⟩ (Function.update ξ 3 false) else 0) +
          3 * (if ξ 0 = false ∧ ξ 2 = true then
              cSq ⟨(0, 2), by decide⟩ (Function.update (Function.update ξ 3 false) 2 false)
            else 0) +
          3 * (if ξ 0 = false ∧ ξ 1 = true then
              cSq ⟨(0, 1), by decide⟩
                (Function.update (Function.update (Function.update ξ 3 false) 2 false) 1 false)
            else 0) := fun ξ ↦ by
    by_cases h0 : ξ 0 = false
    · rw [ite_eq_left h0]
      obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := intra_step_exact_curl_sntct hNf htr x h0
        (ν := 3) (by decide) (fun _ hρ ↦ by omega)
      let ξ3 := Function.update ξ 3 false
      obtain ⟨⟨h2μ, h2t⟩, hb2⟩ := intra_step_exact_curl_sntct hNf htr x h3μ
        (ν := 2) (by decide) (fun ρ hρ ↦ h3t ρ (by omega))
      let ξ2 := Function.update ξ3 2 false
      obtain ⟨⟨h1μ, h1t⟩, hb1⟩ := intra_step_exact_curl_sntct hNf htr x h2μ
        (ν := 1) (by decide) (fun ρ hρ ↦ h2t ρ (by omega))
      let ξ1 := Function.update ξ2 1 false
      have htr0 : A (blockSite4D (Nf := Nf) x ξ1, 0) = 0 := by
        refine htr _ (mem_treeLinkFinset_of_tail_false x fun ρ _ ↦ ?_)
        fin_cases ρ <;>
          first | exact h1μ | exact h1t _ (by decide)
      have hdec : A (blockSite4D (Nf := Nf) x ξ, 0) =
          (A (blockSite4D (Nf := Nf) x ξ, 0) - A (blockSite4D (Nf := Nf) x ξ3, 0)) +
          (A (blockSite4D (Nf := Nf) x ξ3, 0) - A (blockSite4D (Nf := Nf) x ξ2, 0)) +
          (A (blockSite4D (Nf := Nf) x ξ2, 0) - A (blockSite4D (Nf := Nf) x ξ1, 0)) := by
        rw [htr0]; abel
      have hup32 : Function.update ξ 3 false 2 = ξ 2 :=
        Function.update_of_ne (by decide) false ξ
      have hup21 : Function.update (Function.update ξ 3 false) 2 false 1 = ξ 1 := by
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      rw [hup32] at hb2
      rw [hup21] at hb1
      let r3 := if ξ 3 = true then
        ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ3, ⟨(0, 3), by decide⟩)‖ else 0
      let r2 := if ξ 2 = true then
        ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ2, ⟨(0, 2), by decide⟩)‖ else 0
      let r1 := if ξ 1 = true then
        ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ1, ⟨(0, 1), by decide⟩)‖ else 0
      have hn : ‖A (blockSite4D (Nf := Nf) x ξ, 0)‖ ≤ r3 + r2 + r1 := by
        rw [hdec]
        dsimp only [r3, r2, r1, ξ1, ξ2, ξ3]
        have ht1 := norm_add_le
          ((A (blockSite4D (Nf := Nf) x ξ, 0) -
              A (blockSite4D (Nf := Nf) x (Function.update ξ 3 false), 0)) +
            (A (blockSite4D (Nf := Nf) x (Function.update ξ 3 false), 0) -
              A (blockSite4D (Nf := Nf) x
                (Function.update (Function.update ξ 3 false) 2 false), 0)))
          (A (blockSite4D (Nf := Nf) x
              (Function.update (Function.update ξ 3 false) 2 false), 0) -
            A (blockSite4D (Nf := Nf) x
              (Function.update (Function.update (Function.update ξ 3 false) 2 false) 1 false), 0))
        have ht2 := norm_add_le
          (A (blockSite4D (Nf := Nf) x ξ, 0) -
            A (blockSite4D (Nf := Nf) x (Function.update ξ 3 false), 0))
          (A (blockSite4D (Nf := Nf) x (Function.update ξ 3 false), 0) -
            A (blockSite4D (Nf := Nf) x
              (Function.update (Function.update ξ 3 false) 2 false), 0))
        linarith
      have hsq : ‖A (blockSite4D (Nf := Nf) x ξ, 0)‖ ^ 2 ≤
          3 * r3 ^ 2 + 3 * r2 ^ 2 + 3 * r1 ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
        nlinarith [sq_nonneg (r3 - r2), sq_nonneg (r3 - r1), sq_nonneg (r2 - r1)]
      have hr3_sq : r3 ^ 2 =
          if ξ 0 = false ∧ ξ 3 = true then cSq ⟨(0, 3), by decide⟩ ξ3 else 0 := by
        by_cases h3 : ξ 3 = true <;> simp [r3, cSq, h0, h3]
      have hr2_sq : r2 ^ 2 =
          if ξ 0 = false ∧ ξ 2 = true then cSq ⟨(0, 2), by decide⟩ ξ2 else 0 := by
        by_cases h2 : ξ 2 = true <;> simp [r2, cSq, h0, h2]
      have hr1_sq : r1 ^ 2 =
          if ξ 0 = false ∧ ξ 1 = true then cSq ⟨(0, 1), by decide⟩ ξ1 else 0 := by
        by_cases h1 : ξ 1 = true <;> simp [r1, cSq, h0, h1]
      rw [hr3_sq, hr2_sq, hr1_sq] at hsq
      exact hsq
    · simp [h0]
  rw [blockPlaqFinset_sum_eq_pq_bool_sntct hNf A x]
  have hsum_pt : ∀ ξ : Fin 4 → Bool,
      (∑ μ : Fin 4, if ξ μ = false then ‖A (blockSite4D (Nf := Nf) x ξ, μ)‖ ^ 2 else 0) ≤
        3 * (if ξ 0 = false ∧ ξ 1 = true then
              cSq ⟨(0, 1), by decide⟩
                (Function.update (Function.update (Function.update ξ 3 false) 2 false) 1 false)
            else 0) +
        3 * (if ξ 0 = false ∧ ξ 2 = true then
              cSq ⟨(0, 2), by decide⟩ (Function.update (Function.update ξ 3 false) 2 false)
            else 0) +
        3 * (if ξ 0 = false ∧ ξ 3 = true then
              cSq ⟨(0, 3), by decide⟩ (Function.update ξ 3 false) else 0) +
        2 * (if ξ 1 = false ∧ ξ 2 = true then
              cSq ⟨(1, 2), by decide⟩ (Function.update (Function.update ξ 3 false) 2 false)
            else 0) +
        2 * (if ξ 1 = false ∧ ξ 3 = true then
              cSq ⟨(1, 3), by decide⟩ (Function.update ξ 3 false) else 0) +
        (if ξ 2 = false ∧ ξ 3 = true then
              cSq ⟨(2, 3), by decide⟩ (Function.update ξ 3 false) else 0) := fun ξ ↦ by
    rw [Fin.sum_univ_four]
    linarith [hμ0 ξ, hμ1 ξ, hμ2 ξ, hμ3 ξ]
  have hclear1 : ∀ (μ : Fin 4) (f : (Fin 4 → Bool) → ℝ), (∀ ζ, 0 ≤ f ζ) →
      (∑ ξ : Fin 4 → Bool,
        if ξ μ = false ∧ ξ 3 = true then f (Function.update ξ 3 false) else 0) ≤
      ∑ ζ : Fin 4 → Bool, f ζ := fun μ f hf ↦ by
    let g : (Fin 4 → Bool) → ℝ := fun ξ ↦
      if ξ μ = false ∧ ξ 3 = true then f (Function.update ξ 3 false) else 0
    rw [← sum_faceOffsets_pair_eq_sntct 3 g, ← sum_faceOffsets_pair_eq_sntct 3 f]
    refine Finset.sum_le_sum fun η hη ↦ ?_
    have hη3 : η 3 = false := (Finset.mem_filter.mp hη).2
    have hg0 : g η = 0 := by simp [g, hη3]
    have hup_back : Function.update (Function.update η 3 true) 3 false = η := by
      funext j
      by_cases hj : j = 3
      · subst hj; simp [hη3]
      · simp [hj]
    have hg1 : g (Function.update η 3 true) ≤ f η := by
      dsimp [g]
      rw [hup_back]
      split_ifs
      · exact le_rfl
      · exact hf η
    linarith [hf (Function.update η 3 true)]
  have hclear2 : ∀ (μ : Fin 4) (f : (Fin 4 → Bool) → ℝ), (∀ ζ, 0 ≤ f ζ) →
      (∑ ξ : Fin 4 → Bool,
        if ξ μ = false ∧ ξ 2 = true then
          f (Function.update (Function.update ξ 3 false) 2 false) else 0) ≤
      2 * ∑ ζ : Fin 4 → Bool, f ζ := fun μ f hf ↦ by
    have hpt : ∀ ξ : Fin 4 → Bool,
        (if ξ μ = false ∧ ξ 2 = true then
          f (Function.update (Function.update ξ 3 false) 2 false) else 0) ≤
        f (Function.update (Function.update ξ 3 false) 2 false) := fun ξ ↦ by
      split_ifs
      · exact le_rfl
      · exact hf _
    have hsplit : (∑ ξ : Fin 4 → Bool,
          if ξ μ = false ∧ ξ 2 = true then
            f (Function.update (Function.update ξ 3 false) 2 false) else 0) ≤
        ∑ b0 : Bool, ∑ b1 : Bool, 2 * f ![b0, b1, false, false] := by
      calc (∑ ξ : Fin 4 → Bool,
              if ξ μ = false ∧ ξ 2 = true then
                f (Function.update (Function.update ξ 3 false) 2 false) else 0)
          = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
              if (![b0, b1, b2, b3] : Fin 4 → Bool) μ = false ∧ b2 = true then
                f (Function.update (Function.update ![b0, b1, b2, b3] 3 false) 2 false)
              else 0 := by
            rw [sum_bool4_sntct]
            rfl
        _ ≤ ∑ b0 : Bool, ∑ b1 : Bool, 2 * f ![b0, b1, false, false] := by
            refine Finset.sum_le_sum fun b0 _ ↦ Finset.sum_le_sum fun b1 _ ↦ ?_
            have hup : ∀ b3 : Bool,
                Function.update (Function.update ![b0, b1, true, b3] 3 false) 2 false =
                  ![b0, b1, false, false] := fun b3 ↦ by
              funext j; fin_cases j <;> rfl
            simp only [Fintype.sum_bool, Bool.false_eq_true, and_false, ↓reduceIte,
              and_true, hup, add_zero]
            by_cases hm : (![b0, b1, true, false] : Fin 4 → Bool) μ = false <;>
              by_cases hm' : (![b0, b1, true, true] : Fin 4 → Bool) μ = false <;>
              simp [hm, hm'] <;> linarith [hf ![b0, b1, false, false]]
    have hrhs : 2 * (∑ ζ : Fin 4 → Bool, f ζ) =
        (∑ b0 : Bool, ∑ b1 : Bool, 2 * f ![b0, b1, false, false]) +
        2 * (∑ b0 : Bool, ∑ b1 : Bool,
          (f ![b0, b1, false, true] + f ![b0, b1, true, false] + f ![b0, b1, true, true])) := by
      rw [sum_bool4_sntct]
      simp only [Fintype.sum_bool]
      ring
    have hextra : 0 ≤ ∑ b0 : Bool, ∑ b1 : Bool,
        (f ![b0, b1, false, true] + f ![b0, b1, true, false] + f ![b0, b1, true, true]) :=
      Finset.sum_nonneg fun b0 _ ↦ Finset.sum_nonneg fun b1 _ ↦
        add_nonneg (add_nonneg (hf _) (hf _)) (hf _)
    linarith
  have hclear3 : ∀ (f : (Fin 4 → Bool) → ℝ), (∀ ζ, 0 ≤ f ζ) →
      (∑ ξ : Fin 4 → Bool,
        if ξ 0 = false ∧ ξ 1 = true then
          f (Function.update (Function.update (Function.update ξ 3 false) 2 false) 1 false)
        else 0) ≤
      4 * ∑ ζ : Fin 4 → Bool, f ζ := fun f hf ↦ by
    have hsplit : (∑ ξ : Fin 4 → Bool,
          if ξ 0 = false ∧ ξ 1 = true then
            f (Function.update (Function.update (Function.update ξ 3 false) 2 false) 1 false)
          else 0) =
        4 * f ![false, false, false, false] := by
      rw [sum_bool4_sntct]
      have hup : ∀ b2 b3 : Bool,
          Function.update (Function.update (Function.update ![false, true, b2, b3] 3 false)
            2 false) 1 false = ![false, false, false, false] := fun b2 b3 ↦ by
        funext j; fin_cases j <;> rfl
      simp only [Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, ↓reduceIte, hup]
      ring
    have hsingle : f ![false, false, false, false] ≤ ∑ ζ : Fin 4 → Bool, f ζ :=
      Finset.single_le_sum (fun ζ _ ↦ hf ζ) (Finset.mem_univ _)
    linarith
  calc (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          if ξ μ = false then ‖A (blockSite4D (Nf := Nf) x ξ, μ)‖ ^ 2 else 0)
      ≤ ∑ ξ : Fin 4 → Bool,
          (3 * (if ξ 0 = false ∧ ξ 1 = true then
                cSq ⟨(0, 1), by decide⟩
                  (Function.update (Function.update (Function.update ξ 3 false) 2 false) 1 false)
              else 0) +
          3 * (if ξ 0 = false ∧ ξ 2 = true then
                cSq ⟨(0, 2), by decide⟩ (Function.update (Function.update ξ 3 false) 2 false)
              else 0) +
          3 * (if ξ 0 = false ∧ ξ 3 = true then
                cSq ⟨(0, 3), by decide⟩ (Function.update ξ 3 false) else 0) +
          2 * (if ξ 1 = false ∧ ξ 2 = true then
                cSq ⟨(1, 2), by decide⟩ (Function.update (Function.update ξ 3 false) 2 false)
              else 0) +
          2 * (if ξ 1 = false ∧ ξ 3 = true then
                cSq ⟨(1, 3), by decide⟩ (Function.update ξ 3 false) else 0) +
          (if ξ 2 = false ∧ ξ 3 = true then
                cSq ⟨(2, 3), by decide⟩ (Function.update ξ 3 false) else 0)) :=
        Finset.sum_le_sum fun ξ _ ↦ hsum_pt ξ
    _ ≤ 12 * (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ ξ : Fin 4 → Bool, cSq pq ξ) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [sum_pq6_sntct]
        have b01 := hclear3 (cSq ⟨(0, 1), by decide⟩) (hcSq_nn _)
        have b02 := hclear2 0 (cSq ⟨(0, 2), by decide⟩) (hcSq_nn _)
        have b03 := hclear1 0 (cSq ⟨(0, 3), by decide⟩) (hcSq_nn _)
        have b12 := hclear2 1 (cSq ⟨(1, 2), by decide⟩) (hcSq_nn _)
        have b13 := hclear1 1 (cSq ⟨(1, 3), by decide⟩) (hcSq_nn _)
        have b23 := hclear1 2 (cSq ⟨(2, 3), by decide⟩) (hcSq_nn _)
        have nn02 : 0 ≤ ∑ ξ : Fin 4 → Bool, cSq ⟨(0, 2), by decide⟩ ξ :=
          Finset.sum_nonneg fun _ _ ↦ hcSq_nn _ _
        have nn03 : 0 ≤ ∑ ξ : Fin 4 → Bool, cSq ⟨(0, 3), by decide⟩ ξ :=
          Finset.sum_nonneg fun _ _ ↦ hcSq_nn _ _
        have nn12 : 0 ≤ ∑ ξ : Fin 4 → Bool, cSq ⟨(1, 2), by decide⟩ ξ :=
          Finset.sum_nonneg fun _ _ ↦ hcSq_nn _ _
        have nn13 : 0 ≤ ∑ ξ : Fin 4 → Bool, cSq ⟨(1, 3), by decide⟩ ξ :=
          Finset.sum_nonneg fun _ _ ↦ hcSq_nn _ _
        have nn23 : 0 ≤ ∑ ξ : Fin 4 → Bool, cSq ⟨(2, 3), by decide⟩ ξ :=
          Finset.sum_nonneg fun _ _ ↦ hcSq_nn _ _
        linarith

private def pqPairOfNe {μ ν : Fin 4} (hne : μ ≠ ν) :
    { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
  if h : μ < ν then ⟨(μ, ν), h⟩ else ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

private lemma plaqOfNe_eq_pqPairOfNe_sntct {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) {μ ν : Fin 4} (hne : μ ≠ ν) :
    plaqOfNe y hne = (y, pqPairOfNe hne) := by
  unfold plaqOfNe pqPairOfNe
  split_ifs <;> rfl

private lemma two_site_curl_sq_le_plane_sntct {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ}
    (A : Link4D Nf → E) (x : Site4D Nc) {ζ : Fin 4 → Bool} {μ ν : Fin 4}
    (hζμ : ζ μ = false) (hne : μ ≠ ν) :
    ‖linOrientedCurl A (blockSite4D (Nf := Nf) x ζ) μ ν +
        linOrientedCurl A (shiftSite4D (blockSite4D (Nf := Nf) x ζ) μ) μ ν‖ ^ 2 ≤
      2 * (∑ ξ : Fin 4 → Bool,
        ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pqPairOfNe hne)‖ ^ 2) := by
  have hy_sh : shiftSite4D (blockSite4D (Nf := Nf) x ζ) μ =
      blockSite4D (Nf := Nf) x (Function.update ζ μ true) :=
    shiftSite4D_blockSite4D_of_false_sntct x hζμ
  have h1 : ‖linOrientedCurl A (blockSite4D (Nf := Nf) x ζ) μ ν‖ =
      ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ζ, pqPairOfNe hne)‖ := by
    rw [norm_linOrientedCurl_eq_sntct A _ hne, plaqOfNe_eq_pqPairOfNe_sntct]
  have h2 : ‖linOrientedCurl A (shiftSite4D (blockSite4D (Nf := Nf) x ζ) μ) μ ν‖ =
      ‖linPlaqCurl A (blockSite4D (Nf := Nf) x (Function.update ζ μ true), pqPairOfNe hne)‖ := by
    rw [norm_linOrientedCurl_eq_sntct A _ hne, hy_sh, plaqOfNe_eq_pqPairOfNe_sntct]
  let u1 := ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ζ, pqPairOfNe hne)‖
  let u2 := ‖linPlaqCurl A
    (blockSite4D (Nf := Nf) x (Function.update ζ μ true), pqPairOfNe hne)‖
  have hn : ‖linOrientedCurl A (blockSite4D (Nf := Nf) x ζ) μ ν +
      linOrientedCurl A (shiftSite4D (blockSite4D (Nf := Nf) x ζ) μ) μ ν‖ ≤ u1 + u2 := by
    have ht := norm_add_le
      (linOrientedCurl A (blockSite4D (Nf := Nf) x ζ) μ ν)
      (linOrientedCurl A (shiftSite4D (blockSite4D (Nf := Nf) x ζ) μ) μ ν)
    rwa [h1, h2] at ht
  have hsq : ‖linOrientedCurl A (blockSite4D (Nf := Nf) x ζ) μ ν +
      linOrientedCurl A (shiftSite4D (blockSite4D (Nf := Nf) x ζ) μ) μ ν‖ ^ 2 ≤
      2 * (u1 ^ 2 + u2 ^ 2) := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (u1 - u2)]
  have hne_ζ : ζ ≠ Function.update ζ μ true := fun heq ↦ by
    have h := congrFun heq μ
    simp [hζμ] at h
  have hpair_le : u1 ^ 2 + u2 ^ 2 ≤
      ∑ ξ : Fin 4 → Bool,
        ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pqPairOfNe hne)‖ ^ 2 := by
    let g : (Fin 4 → Bool) → ℝ :=
      fun ξ ↦ ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pqPairOfNe hne)‖ ^ 2
    have hsub : ({ζ, Function.update ζ μ true} : Finset (Fin 4 → Bool)) ⊆ Finset.univ :=
      Finset.subset_univ _
    calc u1 ^ 2 + u2 ^ 2
        = ∑ ξ ∈ ({ζ, Function.update ζ μ true} : Finset (Fin 4 → Bool)), g ξ :=
          (Finset.sum_pair (f := g) hne_ζ).symm
      _ ≤ ∑ ξ : Fin 4 → Bool, g ξ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  linarith

private lemma ribbon_step_plane_sq_le_sntct {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) (x : Site4D Nc) {ζ : Fin 4 → Bool} {μ ν : Fin 4} (b : Bool)
    (hζμ : ζ μ = false) (hb_ne : b = true → ν ≠ μ) (hb_ζ : b = true → ζ ν = false) :
    let y := blockSite4D (Nf := Nf) x ζ
    let y' := condStepSite y ν b
    let z := shiftSite4D (shiftSite4D y μ) μ
    (Function.update ζ ν (b || ζ ν)) μ = false ∧
    y' = blockSite4D (Nf := Nf) x (Function.update ζ ν (b || ζ ν)) ∧
    condStepSite z ν b = shiftSite4D (shiftSite4D y' μ) μ ∧
    ‖(linCondStep A y ν b + linLongTwoStep A y' μ - linCondStep A z ν b) -
        linLongTwoStep A y μ‖ ^ 2 ≤
      if hne : μ ≠ ν then
        if b = true then
          2 * (∑ ξ : Fin 4 → Bool,
            ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pqPairOfNe hne)‖ ^ 2)
        else 0
      else 0 := by
  intro y y' z
  have hup_μ : (Function.update ζ ν (b || ζ ν)) μ = false := by
    cases b
    · simp [hζμ]
    · simp [(hb_ne rfl).symm, hζμ]
  have hy'_eq : y' = blockSite4D (Nf := Nf) x (Function.update ζ ν (b || ζ ν)) :=
    condStepSite_blockSite4D_of_false_sntct x b hb_ζ
  refine ⟨hup_μ, hy'_eq, ?_, ?_⟩
  · cases b
    · dsimp only [y', z, condStepSite, Bool.cond_false]
    · have hne : μ ≠ ν := (hb_ne rfl).symm
      dsimp only [y', z, condStepSite, Bool.cond_true]
      rw [shiftSite4D_comm_sntct (shiftSite4D y μ) hne, shiftSite4D_comm_sntct y hne]
  · cases b
    · dsimp only [y', z, condStepSite, linCondStep, Bool.cond_false]
      have hz0 : (0 : E) + linLongTwoStep A y μ - 0 - linLongTwoStep A y μ = 0 := by abel
      rw [hz0, norm_zero, zero_pow two_ne_zero]
      simp
    · have hne : μ ≠ ν := (hb_ne rfl).symm
      rw [dite_eq_left hne, ite_eq_left rfl]
      dsimp only [y', z, condStepSite, linCondStep, Bool.cond_true, linLongTwoStep]
      have hcomm1 : shiftSite4D (shiftSite4D y ν) μ = shiftSite4D (shiftSite4D y μ) ν :=
        shiftSite4D_comm_sntct y hne.symm
      have hid : (A (y, ν) + (A (shiftSite4D y ν, μ) + A (shiftSite4D (shiftSite4D y ν) μ, μ)) -
          A (shiftSite4D (shiftSite4D y μ) μ, ν)) - (A (y, μ) + A (shiftSite4D y μ, μ)) =
          -(linOrientedCurl A y μ ν + linOrientedCurl A (shiftSite4D y μ) μ ν) := by
        unfold linOrientedCurl
        rw [hcomm1]
        abel
      rw [hid, norm_neg]
      exact two_site_curl_sq_le_plane_sntct A x hζμ hne

private lemma linFwdTrans_dblSite4D_id_eq_zero_sntct {E : Type*} [AddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {A : Link4D Nf → E} (htr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), A e = 0)
    (y : Site4D Nc) (η : Fin 4 → Bool) :
    linFwdTrans A (dblSite4D (Nf := Nf) y) η 1 = 0 := by
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 0 (η 0 || ζ0 0)
  let ζ2 : Fin 4 → Bool := Function.update ζ1 1 (η 1 || ζ1 1)
  let ζ3 : Fin 4 → Bool := Function.update ζ2 2 (η 2 || ζ2 2)
  have h0 : dblSite4D (Nf := Nf) y = blockSite4D (Nf := Nf) y ζ0 :=
    (blockSite4D_zero_eq_dbl_sntct y).symm
  have hs0 : condStepSite (blockSite4D (Nf := Nf) y ζ0) 0 (η 0) =
      blockSite4D (Nf := Nf) y ζ1 :=
    condStepSite_blockSite4D_of_false_sntct y (η 0) fun _ ↦ rfl
  have hs1 : condStepSite (blockSite4D (Nf := Nf) y ζ1) 1 (η 1) =
      blockSite4D (Nf := Nf) y ζ2 :=
    condStepSite_blockSite4D_of_false_sntct y (η 1) fun _ ↦
      Function.update_of_ne (by decide) _ _
  have hs2 : condStepSite (blockSite4D (Nf := Nf) y ζ2) 2 (η 2) =
      blockSite4D (Nf := Nf) y ζ3 :=
    condStepSite_blockSite4D_of_false_sntct y (η 2) fun _ ↦ by
      dsimp [ζ2, ζ1, ζ0]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  unfold linFwdTrans
  dsimp only [Equiv.Perm.coe_one, id_eq]
  rw [h0, hs0, hs1, hs2]
  have t0 : linCondStep A (blockSite4D (Nf := Nf) y ζ0) 0 (η 0) = 0 := by
    cases η 0
    · rfl
    · exact htr _ (mem_treeLinkFinset_of_tail_false y fun _ _ ↦ rfl)
  have t1 : linCondStep A (blockSite4D (Nf := Nf) y ζ1) 1 (η 1) = 0 := by
    cases η 1
    · rfl
    · refine htr _ (mem_treeLinkFinset_of_tail_false y fun r hr ↦ ?_)
      have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 1) hr)
      exact Function.update_of_ne hr0 _ _
  have t2 : linCondStep A (blockSite4D (Nf := Nf) y ζ2) 2 (η 2) = 0 := by
    cases η 2
    · rfl
    · refine htr _ (mem_treeLinkFinset_of_tail_false y fun r hr ↦ ?_)
      have hr1 : r ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : (1 : Fin 4) < 2) hr)
      have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 2) hr)
      dsimp [ζ2, ζ1, ζ0]
      rw [Function.update_of_ne hr1, Function.update_of_ne hr0]
  have t3 : linCondStep A (blockSite4D (Nf := Nf) y ζ3) 3 (η 3) = 0 := by
    cases η 3
    · rfl
    · refine htr _ (mem_treeLinkFinset_of_tail_false y fun r hr ↦ ?_)
      have hr2 : r ≠ 2 := ne_of_gt (lt_of_lt_of_le (by decide : (2 : Fin 4) < 3) hr)
      have hr1 : r ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : (1 : Fin 4) < 3) hr)
      have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 3) hr)
      dsimp [ζ3, ζ2, ζ1, ζ0]
      rw [Function.update_of_ne hr2, Function.update_of_ne hr1, Function.update_of_ne hr0]
  rw [t0, t1, t2, t3]
  abel

private lemma path_sub_corner_sq_le_plane_sntct {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) (x : Site4D Nc) (μ : Fin 4)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D μ) (σ : Equiv.Perm (Fin 4)) :
    ‖linStapledPath A (x, μ) η σ - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2 ≤
      6 * (∑ ν : Fin 4,
        if hne : μ ≠ ν then
          if η ν = true then
            ∑ ξ : Fin 4 → Bool,
              ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pqPairOfNe hne)‖ ^ 2
          else 0
        else 0) := by
  have hημ : η μ = false := (Finset.mem_filter.mp hη).2
  have hb_ne : ∀ i : Fin 4, η (σ i) = true → σ i ≠ μ := fun i hi h_eq ↦ by
    rw [h_eq, hημ] at hi; exact Bool.false_ne_true hi
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have h1_ζ : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ζ : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have h3_ζ : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
    have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
  obtain ⟨hζ1μ, hy1, hz1, hd0⟩ := ribbon_step_plane_sq_le_sntct hNf A x
    (ζ := ζ0) (μ := μ) (ν := σ 0) (η (σ 0)) rfl (hb_ne 0) (fun _ ↦ rfl)
  obtain ⟨hζ2μ, hy2, hz2, hd1⟩ := ribbon_step_plane_sq_le_sntct hNf A x
    (ζ := ζ1) (μ := μ) (ν := σ 1) (η (σ 1)) hζ1μ (hb_ne 1) h1_ζ
  obtain ⟨hζ3μ, hy3, hz3, hd2⟩ := ribbon_step_plane_sq_le_sntct hNf A x
    (ζ := ζ2) (μ := μ) (ν := σ 2) (η (σ 2)) hζ2μ (hb_ne 2) h2_ζ
  obtain ⟨_, hy4, _, hd3⟩ := ribbon_step_plane_sq_le_sntct hNf A x
    (ζ := ζ3) (μ := μ) (ν := σ 3) (η (σ 3)) hζ3μ (hb_ne 3) h3_ζ
  let y0 := dblSite4D (Nf := Nf) x
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  let y4 := condStepSite y3 (σ 3) (η (σ 3))
  let z0 := dblSite4D (Nf := Nf) (shiftSite4D x μ)
  let z1 := condStepSite z0 (σ 0) (η (σ 0))
  let z2 := condStepSite z1 (σ 1) (η (σ 1))
  let z3 := condStepSite z2 (σ 2) (η (σ 2))
  have hy0_eq : blockSite4D (Nf := Nf) x ζ0 = y0 := blockSite4D_zero_eq_dbl_sntct x
  have hy1_eq : blockSite4D (Nf := Nf) x ζ1 = y1 := by dsimp [y1]; rw [← hy0_eq]; exact hy1.symm
  have hy2_eq : blockSite4D (Nf := Nf) x ζ2 = y2 := by dsimp [y2]; rw [← hy1_eq]; exact hy2.symm
  have hy3_eq : blockSite4D (Nf := Nf) x ζ3 = y3 := by dsimp [y3]; rw [← hy2_eq]; exact hy3.symm
  have hy4_end : y4 = blockSite4D (Nf := Nf) x η := condStepSite_four_from_dbl_sntct x η σ
  have hz0_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ0) μ) μ = z0 := by
    rw [hy0_eq]; exact shift2_dblSite4D_eq_sntct hNf x μ
  have hz1_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ1) μ) μ = z1 := by
    dsimp [z1]; rw [← hz0_eq, hz1, hy1]
  have hz2_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ2) μ) μ = z2 := by
    dsimp [z2]; rw [← hz1_eq, hz2, hy2]
  have hz3_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ3) μ) μ = z3 := by
    dsimp [z3]; rw [← hz2_eq, hz3, hy3]
  have hy4_step : condStepSite (blockSite4D (Nf := Nf) x ζ3) (σ 3) (η (σ 3)) = y4 := by
    dsimp [y4]; rw [hy3_eq]
  let s0 := (linCondStep A (blockSite4D (Nf := Nf) x ζ0) (σ 0) (η (σ 0)) +
    linLongTwoStep A (condStepSite (blockSite4D (Nf := Nf) x ζ0) (σ 0) (η (σ 0))) μ -
    linCondStep A (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ0) μ) μ) (σ 0) (η (σ 0))) -
    linLongTwoStep A (blockSite4D (Nf := Nf) x ζ0) μ
  let s1 := (linCondStep A (blockSite4D (Nf := Nf) x ζ1) (σ 1) (η (σ 1)) +
    linLongTwoStep A (condStepSite (blockSite4D (Nf := Nf) x ζ1) (σ 1) (η (σ 1))) μ -
    linCondStep A (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ1) μ) μ) (σ 1) (η (σ 1))) -
    linLongTwoStep A (blockSite4D (Nf := Nf) x ζ1) μ
  let s2 := (linCondStep A (blockSite4D (Nf := Nf) x ζ2) (σ 2) (η (σ 2)) +
    linLongTwoStep A (condStepSite (blockSite4D (Nf := Nf) x ζ2) (σ 2) (η (σ 2))) μ -
    linCondStep A (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ2) μ) μ) (σ 2) (η (σ 2))) -
    linLongTwoStep A (blockSite4D (Nf := Nf) x ζ2) μ
  let s3 := (linCondStep A (blockSite4D (Nf := Nf) x ζ3) (σ 3) (η (σ 3)) +
    linLongTwoStep A (condStepSite (blockSite4D (Nf := Nf) x ζ3) (σ 3) (η (σ 3))) μ -
    linCondStep A (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ3) μ) μ) (σ 3) (η (σ 3))) -
    linLongTwoStep A (blockSite4D (Nf := Nf) x ζ3) μ
  have htel : linStapledPath A (x, μ) η σ - linLongTwoStep A y0 μ = s0 + s1 + s2 + s3 := by
    dsimp only [s0, s1, s2, s3]
    rw [hy4_step, hz0_eq, hz1_eq, hz2_eq, hz3_eq, hy0_eq, hy1_eq, hy2_eq, hy3_eq]
    unfold linStapledPath linFwdTrans
    dsimp only [y0, y1, y2, y3, z0, z1, z2, z3]
    rw [← hy4_end]; abel
  -- One of `s0, s1, s2, s3` has `σ k = μ` and therefore vanishes!
  have hs_zero_at : (σ 0 = μ → s0 = 0) ∧ (σ 1 = μ → s1 = 0) ∧
      (σ 2 = μ → s2 = 0) ∧ (σ 3 = μ → s3 = 0) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · dsimp only [s0, s1, s2, s3]
      rw [h, hημ]
      simp only [condStepSite, linCondStep, Bool.cond_false]
      abel
  have hn3_sq : ‖s0 + s1 + s2 + s3‖ ^ 2 ≤
      3 * (‖s0‖ ^ 2 + ‖s1‖ ^ 2 + ‖s2‖ ^ 2 + ‖s3‖ ^ 2) := by
    have hk : σ.symm μ = 0 ∨ σ.symm μ = 1 ∨ σ.symm μ = 2 ∨ σ.symm μ = 3 :=
      (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) (σ.symm μ)
    rcases hk with h0 | h1 | h2 | h3
    · have hs0 : s0 = 0 := hs_zero_at.1 (by rw [← h0]; exact σ.apply_symm_apply μ)
      rw [hs0, zero_add, norm_zero, zero_pow two_ne_zero, zero_add]
      have hn : ‖s1 + s2 + s3‖ ≤ ‖s1‖ + ‖s2‖ + ‖s3‖ :=
        (norm_add_le (s1 + s2) s3).trans (add_le_add (norm_add_le s1 s2) le_rfl)
      have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖s1‖ - ‖s2‖), sq_nonneg (‖s1‖ - ‖s3‖), sq_nonneg (‖s2‖ - ‖s3‖)]
    · have hs1 : s1 = 0 := hs_zero_at.2.1 (by rw [← h1]; exact σ.apply_symm_apply μ)
      rw [hs1, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
      have hn : ‖s0 + s2 + s3‖ ≤ ‖s0‖ + ‖s2‖ + ‖s3‖ :=
        (norm_add_le (s0 + s2) s3).trans (add_le_add (norm_add_le s0 s2) le_rfl)
      have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖s0‖ - ‖s2‖), sq_nonneg (‖s0‖ - ‖s3‖), sq_nonneg (‖s2‖ - ‖s3‖)]
    · have hs2 : s2 = 0 := hs_zero_at.2.2.1 (by rw [← h2]; exact σ.apply_symm_apply μ)
      rw [hs2, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
      have hn : ‖s0 + s1 + s3‖ ≤ ‖s0‖ + ‖s1‖ + ‖s3‖ :=
        (norm_add_le (s0 + s1) s3).trans (add_le_add (norm_add_le s0 s1) le_rfl)
      have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖s0‖ - ‖s1‖), sq_nonneg (‖s0‖ - ‖s3‖), sq_nonneg (‖s1‖ - ‖s3‖)]
    · have hs3 : s3 = 0 := hs_zero_at.2.2.2 (by rw [← h3]; exact σ.apply_symm_apply μ)
      rw [hs3, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
      have hn : ‖s0 + s1 + s2‖ ≤ ‖s0‖ + ‖s1‖ + ‖s2‖ :=
        (norm_add_le (s0 + s1) s2).trans (add_le_add (norm_add_le s0 s1) le_rfl)
      have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖s0‖ - ‖s1‖), sq_nonneg (‖s0‖ - ‖s2‖), sq_nonneg (‖s1‖ - ‖s2‖)]
  let g : Fin 4 → ℝ := fun ν ↦
    if hne : μ ≠ ν then
      if η ν = true then
        ∑ ξ : Fin 4 → Bool,
          ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pqPairOfNe hne)‖ ^ 2
      else 0
    else 0
  have h2g : ∀ k : Fin 4,
      (if hne : μ ≠ σ k then
        if η (σ k) = true then
          2 * (∑ ξ : Fin 4 → Bool,
            ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pqPairOfNe hne)‖ ^ 2)
        else 0
      else 0) = 2 * g (σ k) := fun k ↦ by
    dsimp [g]; split_ifs <;> ring
  rw [h2g 0] at hd0
  rw [h2g 1] at hd1
  rw [h2g 2] at hd2
  rw [h2g 3] at hd3
  have hperm_sum : g (σ 0) + g (σ 1) + g (σ 2) + g (σ 3) = ∑ ν : Fin 4, g ν := by
    have hs := Equiv.sum_comp σ g
    rwa [Fin.sum_univ_four] at hs
  change ‖linStapledPath A (x, μ) η σ - linLongTwoStep A y0 μ‖ ^ 2 ≤ 6 * ∑ ν : Fin 4, g ν
  rw [htel]
  linarith

private lemma double_plane_sum_eq_two_mul_sntct
    (P : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      if hne : μ ≠ ν then P (pqPairOfNe hne) else 0) = 2 * ∑ pq, P pq := by
  rw [sum_pq6_sntct]
  simp [Fin.sum_univ_four, pqPairOfNe]
  ring

private lemma weighted_four_sq_le_sntct {w u0 u1 u2 u3 : ℝ}
    (hw : 0 ≤ w) (h : w ≤ u0 + u1 + u2 + u3) :
    w ^ 2 ≤ 8 * u0 ^ 2 + (8 / 3 : ℝ) * u1 ^ 2 + (8 / 3 : ℝ) * u2 ^ 2 + 8 * u3 ^ 2 := by
  have hp := pow_le_pow_left₀ hw h 2
  nlinarith [sq_nonneg (3 * u0 - u1), sq_nonneg (3 * u0 - u2),
    sq_nonneg (u0 - u3), sq_nonneg (u1 - u2),
    sq_nonneg (u1 - 3 * u3), sq_nonneg (u2 - 3 * u3)]

private def linkBlockEquiv_sntct {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (Site4D Nc × (Fin 4 → Bool) × Fin 4) ≃ Link4D Nf where
  toFun q := (blockSite4D (Nf := Nf) q.1 q.2.1, q.2.2)
  invFun e := (((blockSiteEquiv hNf).symm e.1).1, ((blockSiteEquiv hNf).symm e.1).2, e.2)
  left_inv := fun ⟨x, ξ, μ⟩ ↦ by
    have h : (blockSiteEquiv hNf) (x, ξ) = blockSite4D (Nf := Nf) x ξ := rfl
    simp [← h]
  right_inv := fun ⟨y, μ⟩ ↦ Prod.ext ((blockSiteEquiv hNf).right_inv y) rfl

private lemma sum_links_eq_block_sum_sntct {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : Link4D Nf → ℝ) :
    (∑ e : Link4D Nf, f e) =
      ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        f (blockSite4D (Nf := Nf) x ξ, μ) := by
  rw [← Equiv.sum_comp (linkBlockEquiv_sntct hNf) f]
  simp only [Fintype.sum_prod_type]
  rfl

private lemma exit_bond_norm_sq_le_sntct
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (A : Link4D Nf → E)
    (htr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), A e = 0)
    (x : Site4D Nc) (μ : Fin 4) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D μ) :
    ‖A (blockSite4D (Nf := Nf) x (Function.update η μ true), μ)‖ ^ 2 ≤
      8 * ‖linStapledAvg A (x, μ)‖ ^ 2 +
      (8 / 3 : ℝ) * ‖linStapledPath A (x, μ) η 1 -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2 +
      (8 / 3 : ℝ) * ‖linStapledAvg A (x, μ) -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2 +
      8 * (if η μ = false then ‖A (blockSite4D (Nf := Nf) x η, μ)‖ ^ 2 else 0) := by
  have hημ : η μ = false := (Finset.mem_filter.mp hη).2
  rw [ite_eq_left hημ]
  have hp1 : linStapledPath A (x, μ) η 1 =
      A (blockSite4D (Nf := Nf) x η, μ) +
        A (blockSite4D (Nf := Nf) x (Function.update η μ true), μ) := by
    unfold linStapledPath linLongTwoStep
    have hid0 : linFwdTrans A (dblSite4D (Nf := Nf) x) η 1 = 0 :=
      linFwdTrans_dblSite4D_id_eq_zero_sntct htr x η
    have hid1 : linFwdTrans A (dblSite4D (Nf := Nf) (shiftSite4D x μ)) η 1 = 0 :=
      linFwdTrans_dblSite4D_id_eq_zero_sntct htr (shiftSite4D x μ) η
    rw [hid0, hid1, shiftSite4D_blockSite4D_of_false_sntct x hημ]
    abel
  have hexit_eq : A (blockSite4D (Nf := Nf) x (Function.update η μ true), μ) =
      linStapledAvg A (x, μ) +
        (linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) -
        (linStapledAvg A (x, μ) - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) -
        A (blockSite4D (Nf := Nf) x η, μ) := by
    rw [hp1]; abel
  have hn : ‖A (blockSite4D (Nf := Nf) x (Function.update η μ true), μ)‖ ≤
      ‖linStapledAvg A (x, μ)‖ +
        ‖linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ +
        ‖linStapledAvg A (x, μ) - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ +
        ‖A (blockSite4D (Nf := Nf) x η, μ)‖ := by
    rw [hexit_eq]
    have h1 := norm_sub_le
      (linStapledAvg A (x, μ) +
        (linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) -
        (linStapledAvg A (x, μ) - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ))
      (A (blockSite4D (Nf := Nf) x η, μ))
    have h2 := norm_sub_le
      (linStapledAvg A (x, μ) +
        (linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ))
      (linStapledAvg A (x, μ) - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ)
    have h3 := norm_add_le
      (linStapledAvg A (x, μ))
      (linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ)
    linarith
  exact weighted_four_sq_le_sntct (norm_nonneg _) hn

private lemma face_sum_le_twentyfour_plane_sntct (μ : Fin 4)
    (f : (Fin 4 → Bool) → ℝ) (P : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ)
    (hf : ∀ η ∈ faceOffsets4D μ, f η ≤
      6 * ∑ ν : Fin 4, if hne : μ ≠ ν then
        if η ν = true then P (pqPairOfNe hne) else 0 else 0) :
    (∑ η ∈ faceOffsets4D μ, f η) ≤
      24 * ∑ ν : Fin 4, if hne : μ ≠ ν then P (pqPairOfNe hne) else 0 := by
  calc (∑ η ∈ faceOffsets4D μ, f η)
      ≤ ∑ η ∈ faceOffsets4D μ,
          6 * ∑ ν : Fin 4, if hne : μ ≠ ν then
            if η ν = true then P (pqPairOfNe hne) else 0 else 0 :=
        Finset.sum_le_sum hf
    _ = 6 * ∑ ν : Fin 4, ∑ η ∈ faceOffsets4D μ,
          (if hne : μ ≠ ν then if η ν = true then P (pqPairOfNe hne) else 0 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = 24 * ∑ ν : Fin 4, if hne : μ ≠ ν then P (pqPairOfNe hne) else 0 := by
        have hinner : ∀ ν : Fin 4,
            (∑ η ∈ faceOffsets4D μ,
              if hne : μ ≠ ν then if η ν = true then P (pqPairOfNe hne) else 0 else 0) =
            if hne : μ ≠ ν then 4 * P (pqPairOfNe hne) else 0 := fun ν ↦ by
          by_cases hne : μ ≠ ν
          · simp only [dite_eq_left hne, ← Finset.sum_filter, Finset.sum_const,
              nsmul_eq_mul, card_faceOffsets_true_eq_sntct μ ν, ite_eq_right hne.symm]
            norm_num
          · simp [hne]
        simp_rw [hinner]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        split_ifs <;> ring

private lemma avg_192_norm_sq_le_sntct
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Fin 4) (pathVal : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → E)
    (c : E) (B : ℝ)
    (hface : ∀ σ : Equiv.Perm (Fin 4),
      (∑ η ∈ faceOffsets4D μ, ‖pathVal η σ - c‖ ^ 2) ≤ 24 * B) :
    8 * ‖(1 / 192 : ℝ) •
        (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), pathVal η σ) - c‖ ^ 2 ≤
      24 * B := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hcard_face : (faceOffsets4D μ).card = 8 := by fin_cases μ <;> decide
  have hsum_c : (1 / 192 : ℝ) •
      (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), c) = c := by
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face,
      ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul, smul_smul]; norm_num
  have hdiff : (1 / 192 : ℝ) •
        (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), pathVal η σ) - c =
      (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        (pathVal η σ - c) := by
    have hrhs : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), (pathVal η σ - c)) =
        (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), pathVal η σ) -
          (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), c) := by
      simp only [Finset.sum_sub_distrib]
    rw [hrhs, smul_sub, hsum_c]
  have hn_le : ‖∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), (pathVal η σ - c)‖ ≤
      ∑ p ∈ (faceOffsets4D μ) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
        ‖pathVal p.1 p.2 - c‖ := by
    rw [Finset.sum_product (faceOffsets4D μ) Finset.univ (fun p ↦ ‖pathVal p.1 p.2 - c‖)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ ↦ norm_sum_le _ _)
  have hsq_le : ‖∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        (pathVal η σ - c)‖ ^ 2 ≤
      192 * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        ‖pathVal η σ - c‖ ^ 2 := by
    have h1 := (pow_le_pow_left₀ (norm_nonneg _) hn_le 2).trans
      (sq_sum_le_card_mul_sum_sq_sntct
        ((faceOffsets4D μ) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4))))
        (fun p ↦ ‖pathVal p.1 p.2 - c‖))
    have hcard : (((faceOffsets4D μ) ×ˢ
        (Finset.univ : Finset (Equiv.Perm (Fin 4)))).card : ℝ) = 192 := by
      rw [Finset.card_product, hcard_face, Finset.card_univ, hcard_perm]; norm_num
    rw [hcard, Finset.sum_product (faceOffsets4D μ) Finset.univ
      (fun p ↦ ‖pathVal p.1 p.2 - c‖ ^ 2)] at h1
    exact h1
  have hsigma : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        ‖pathVal η σ - c‖ ^ 2) ≤ 24 * (24 * B) := by
    rw [Finset.sum_comm]
    calc (∑ σ : Equiv.Perm (Fin 4), ∑ η ∈ faceOffsets4D μ, ‖pathVal η σ - c‖ ^ 2)
        ≤ ∑ _σ : Equiv.Perm (Fin 4), 24 * B := Finset.sum_le_sum fun σ _ ↦ hface σ
      _ = 24 * (24 * B) := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, nsmul_eq_mul]
          ring
  have hnorm_smul : ‖(1 / 192 : ℝ) •
        (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), pathVal η σ) - c‖ ^ 2 =
      (1 / 192 : ℝ) ^ 2 * ‖∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        (pathVal η σ - c)‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192), mul_pow]
  calc 8 * ‖(1 / 192 : ℝ) •
          (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), pathVal η σ) - c‖ ^ 2
      = 8 * (1 / 192 : ℝ) ^ 2 * ‖∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (pathVal η σ - c)‖ ^ 2 := by rw [hnorm_smul]; ring
    _ ≤ 8 * (1 / 192 : ℝ) ^ 2 * (192 * (24 * (24 * B))) :=
        mul_le_mul_of_nonneg_left
          (hsq_le.trans (mul_le_mul_of_nonneg_left hsigma (by norm_num)))
          (by norm_num)
    _ = 24 * B := by ring

private lemma cell_exit_and_intra_combine_sntct
    (valSq : (Fin 4 → Bool) → Fin 4 → ℝ)
    (avgSq : Fin 4 → ℝ)
    (p1Sq : Fin 4 → (Fin 4 → Bool) → ℝ)
    (devSq : Fin 4 → ℝ)
    (P : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ)
    (PSum : ℝ)
    (hPSum : (∑ pq, P pq) = PSum)
    (hintra : (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
      if ξ μ = false then valSq ξ μ else 0) ≤ 12 * PSum)
    (hexit_pt : ∀ (μ : Fin 4) (η : Fin 4 → Bool), η ∈ faceOffsets4D μ →
      valSq (Function.update η μ true) μ ≤
        8 * avgSq μ + (8 / 3 : ℝ) * p1Sq μ η + (8 / 3 : ℝ) * devSq μ +
          8 * (if η μ = false then valSq η μ else 0))
    (hp1_sum : ∀ μ : Fin 4, (∑ η ∈ faceOffsets4D μ, p1Sq μ η) ≤
      24 * ∑ ν : Fin 4, if hne : μ ≠ ν then P (pqPairOfNe hne) else 0)
    (hdev : ∀ μ : Fin 4, 8 * devSq μ ≤
      24 * ∑ ν : Fin 4, if hne : μ ≠ ν then P (pqPairOfNe hne) else 0) :
    (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, valSq ξ μ) ≤
      64 * (∑ μ : Fin 4, avgSq μ) + 364 * PSum := by
  have hcard_face : ∀ μ : Fin 4, (faceOffsets4D μ).card = 8 := fun μ ↦ by
    fin_cases μ <;> decide
  have hsplit_cell : (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, valSq ξ μ) =
      (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then valSq ξ μ else 0) +
      (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, valSq (Function.update η μ true) μ) := by
    have hpair : ∀ μ : Fin 4, (∑ ξ : Fin 4 → Bool, valSq ξ μ) =
        (∑ ξ : Fin 4 → Bool, if ξ μ = false then valSq ξ μ else 0) +
        (∑ η ∈ faceOffsets4D μ, valSq (Function.update η μ true) μ) := fun μ ↦ by
      rw [← sum_faceOffsets_pair_eq_sntct μ (fun ξ ↦ valSq ξ μ), Finset.sum_add_distrib]
      congr 1
      unfold faceOffsets4D
      rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun μ _ ↦ hpair μ, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have hmu_pt : ∀ μ : Fin 4,
      (∑ η ∈ faceOffsets4D μ, valSq (Function.update η μ true) μ) ≤
        64 * avgSq μ +
          128 * (∑ ν : Fin 4, if hne : μ ≠ ν then P (pqPairOfNe hne) else 0) +
          8 * (∑ ξ : Fin 4 → Bool, if ξ μ = false then valSq ξ μ else 0) := fun μ ↦ by
    have hs := Finset.sum_le_sum fun η hη ↦ hexit_pt μ η hη
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      hcard_face μ, nsmul_eq_mul] at hs
    have hintra_eq : (∑ η ∈ faceOffsets4D μ, if η μ = false then valSq η μ else 0) =
        ∑ ξ : Fin 4 → Bool, if ξ μ = false then valSq ξ μ else 0 := by
      unfold faceOffsets4D
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      split_ifs <;> rfl
    rw [hintra_eq] at hs
    linarith [hp1_sum μ, hdev μ]
  have hexit_tot : (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ,
        valSq (Function.update η μ true) μ) ≤
      64 * (∑ μ : Fin 4, avgSq μ) + 256 * PSum +
        8 * (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          if ξ μ = false then valSq ξ μ else 0) := by
    calc (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, valSq (Function.update η μ true) μ)
        ≤ ∑ μ : Fin 4,
            (64 * avgSq μ +
              128 * (∑ ν : Fin 4, if hne : μ ≠ ν then P (pqPairOfNe hne) else 0) +
              8 * (∑ ξ : Fin 4 → Bool, if ξ μ = false then valSq ξ μ else 0)) :=
          Finset.sum_le_sum fun μ _ ↦ hmu_pt μ
      _ = 64 * (∑ μ : Fin 4, avgSq μ) + 256 * PSum +
            8 * (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
              if ξ μ = false then valSq ξ μ else 0) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
            double_plane_sum_eq_two_mul_sntct P, hPSum]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun μ ξ ↦ if ξ μ = false then valSq ξ μ else 0)]
          ring
  rw [hsplit_cell]
  linarith

private lemma any_treeZero_plaq_stapled_sum_le_sntct
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E)
    (htr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), A e = 0) :
    (∑ e : Link4D Nf, ‖A e‖ ^ 2) ≤
      64 * (∑ ℓ : Link4D Nc, ‖linStapledAvg A ℓ‖ ^ 2) +
        364 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2) := by
  have hplaq_part : (∑ x : Site4D Nc,
        ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) =
      ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
    unfold blockPlaqFinset
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ ‖linPlaqCurl A p‖ ^ 2)
  have hcoarse_link : (∑ x : Site4D Nc, ∑ μ : Fin 4, ‖linStapledAvg A (x, μ)‖ ^ 2) =
      ∑ ℓ : Link4D Nc, ‖linStapledAvg A ℓ‖ ^ 2 :=
    (Fintype.sum_prod_type (fun ℓ : Link4D Nc ↦ ‖linStapledAvg A ℓ‖ ^ 2)).symm
  have hcell_bound : ∀ x : Site4D Nc,
      (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, ‖A (blockSite4D (Nf := Nf) x ξ, μ)‖ ^ 2) ≤
        64 * (∑ μ : Fin 4, ‖linStapledAvg A (x, μ)‖ ^ 2) +
          364 * (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) := fun x ↦
    cell_exit_and_intra_combine_sntct
      (fun ξ μ ↦ ‖A (blockSite4D (Nf := Nf) x ξ, μ)‖ ^ 2)
      (fun μ ↦ ‖linStapledAvg A (x, μ)‖ ^ 2)
      (fun μ η ↦ ‖linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2)
      (fun μ ↦ ‖linStapledAvg A (x, μ) - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2)
      (fun pq ↦ ∑ ξ : Fin 4 → Bool, ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pq)‖ ^ 2)
      (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2)
      (blockPlaqFinset_sum_eq_pq_bool_sntct hNf A x).symm
      (intraNonTree_sum_sq_le_twelve_intraPlaq hNf htr x)
      (fun μ _ hη ↦ exit_bond_norm_sq_le_sntct A htr x μ hη)
      (fun μ ↦ face_sum_le_twentyfour_plane_sntct μ
        (fun η ↦
          ‖linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2)
        (fun pq ↦ ∑ ξ : Fin 4 → Bool, ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pq)‖ ^ 2)
        (fun _ hη ↦ path_sub_corner_sq_le_plane_sntct hNf A x μ hη 1))
      (fun μ ↦ avg_192_norm_sq_le_sntct μ (fun η σ ↦ linStapledPath A (x, μ) η σ)
        (linLongTwoStep A (dblSite4D (Nf := Nf) x) μ)
        (∑ ν : Fin 4, if hne : μ ≠ ν then
          (∑ ξ : Fin 4 → Bool,
            ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pqPairOfNe hne)‖ ^ 2) else 0)
        (fun σ ↦ face_sum_le_twentyfour_plane_sntct μ
          (fun η ↦
            ‖linStapledPath A (x, μ) η σ - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2)
          (fun pq ↦ ∑ ξ : Fin 4 → Bool, ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pq)‖ ^ 2)
          (fun _ hη ↦ path_sub_corner_sq_le_plane_sntct hNf A x μ hη σ)))
  rw [sum_links_eq_block_sum_sntct hNf (fun e ↦ ‖A e‖ ^ 2)]
  calc (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          ‖A (blockSite4D (Nf := Nf) x ξ, μ)‖ ^ 2)
      ≤ ∑ x : Site4D Nc,
          (64 * (∑ μ : Fin 4, ‖linStapledAvg A (x, μ)‖ ^ 2) +
            364 * (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2)) :=
        Finset.sum_le_sum fun x _ ↦ hcell_bound x
    _ = 64 * (∑ ℓ : Link4D Nc, ‖linStapledAvg A ℓ‖ ^ 2) +
          364 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hcoarse_link, hplaq_part]

/-- **SNTCT3b (`sharpNonTree_plaq_stapled_sum_le`):**
    On every doubled four-dimensional torus `Nf = 2 * Nc` and every normed real vector space `E`,
    every `49 |Nc|`-bond non-tree fluctuation `W : NonTreeLink4D Nc Nf → E` obeys
    `∑ w, ‖W w‖ ^ 2 ≤ 64 * ∑ ℓ, ‖linStapledAvg (extendTreeZero W) ℓ‖ ^ 2 +
      364 * ∑ p, ‖linPlaqCurl (extendTreeZero W) p‖ ^ 2`
    (`127×` tighter than `46208`). -/
theorem sharpNonTree_plaq_stapled_sum_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W : NonTreeLink4D Nc Nf → E) :
    (∑ w : NonTreeLink4D Nc Nf, ‖W w‖ ^ 2) ≤
      64 * (∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero W) ℓ‖ ^ 2) +
        364 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero W) p‖ ^ 2) := by
  rw [← sum_norm_sq_extendTreeZero W]
  exact any_treeZero_plaq_stapled_sum_le_sntct hNf (extendTreeZero W)
    (fun e he ↦ extendTreeZero_mem_tree W he)

/-- Sharp `Nc`-independent coercivity constant `min (1 / 364) (a / 64)` (`= 1 / 364` at `a = 8`). -/
def sharpNonTreeCoercivityConst (a : ℝ) : ℝ :=
  min (1 / 364) (a / 64)

/-- **SNTCT3c (`quadFormMat_nonTreeHessMat_ge_sharpCoercivity`):**
    `sharpNonTreeCoercivityConst a * ∑ i, (φ i) ^ 2 ≤ quadFormMat (nonTreeHessMat Nc a) φ`
    for all `a > 0` and every four-dimensional torus `Nc`. -/
theorem quadFormMat_nonTreeHessMat_ge_sharpCoercivity
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 < a)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    sharpNonTreeCoercivityConst a * (∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2) ≤
      quadFormMat (nonTreeHessMat Nc a) φ := by
  let Nf : Fin 4 → ℕ := fun μ ↦ 2 * Nc μ
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  have instNf : ∀ μ : Fin 4, NeZero (Nf μ) := fun μ ↦
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩
  let W : NonTreeLink4D Nc Nf → ℝ := φ ∘ (nonTreeCellEquiv hNf).symm
  have hW_comp : W ∘ nonTreeCellEquiv hNf = φ := by
    funext i; dsimp [W]; simp
  have hW_norm : (∑ w : NonTreeLink4D Nc Nf, ‖W w‖ ^ 2) =
      ∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2 := by
    rw [← Equiv.sum_comp (nonTreeCellEquiv hNf) (fun w ↦ ‖W w‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : W (nonTreeCellEquiv hNf i) = φ i := congrFun hW_comp i
    rw [hi, Real.norm_eq_abs, sq_abs]
  have hsum := @sharpNonTree_plaq_stapled_sum_le ℝ _ _ Nc Nf _ instNf hNf W
  rw [hW_norm] at hsum
  have hfine := @quadFormMat_nonTreeHessMat_eq_fine Nc Nf _ instNf hNf a W
  rw [hW_comp] at hfine
  have hc_pos : 0 < sharpNonTreeCoercivityConst a :=
    lt_min (by norm_num) (by linarith)
  have hc1 : sharpNonTreeCoercivityConst a ≤ 1 / 364 := min_le_left _ _
  have hc2 : sharpNonTreeCoercivityConst a ≤ a / 64 := min_le_right _ _
  have hS1_nn : 0 ≤ ∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero W) ℓ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS2_nn : 0 ≤ ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero W) p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm := mul_le_mul_of_nonneg_left hsum hc_pos.le
  rw [hfine]
  nlinarith

/-- Non-zero `49 |Nc|` exit-toron mode (`1` on `μ = 0, ξ 0 = true`, `0` elsewhere). -/
def toronCellMode (Nc : Fin 4 → ℕ) : Site4D Nc × CellNonTreeIdx → ℝ :=
  fun i ↦ if i.2.1.2 = 0 ∧ i.2.1.1 0 = true then 1 else 0

private lemma cellVal_toronCellMode_eq_sntct {Nc : Fin 4 → ℕ}
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (toronCellMode Nc) x ξ ρ = if ρ = 0 ∧ ξ 0 = true then 1 else 0 := by
  unfold cellVal toronCellMode
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]
    have ht : isCellTreeLink (ξ, ρ) = true := Bool.eq_true_of_not_eq_false h
    unfold isCellTreeLink at ht
    have hall := of_decide_eq_true ht
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have hξ0 : ξ 0 = false := hall 0 le_rfl
      simp [hξ0]
    · simp [hρ0]

/-- **SNTCT3d (`toronCellMode_quadFormMat_eq_div_eight` — TWO-SIDED `< 3` WITNESS):**
    On every four-dimensional torus `Nc`, `0 < ∑ i, (toronCellMode Nc i) ^ 2` and
    `quadFormMat (nonTreeHessMat Nc a) (toronCellMode Nc) = (a / 8) * ∑ i, (toronCellMode Nc i) ^ 2`
    for every `a : ℝ`. At `a = aBlockUV = 8`, `quadFormMat = 1 * ∑ (φ i) ^ 2 < 3 * ∑ (φ i) ^ 2`,
    refuting naive transfer of the `[3, 11]` frozen-face interior spectrum to `nonTreeHessMat`. -/
theorem toronCellMode_quadFormMat_eq_div_eight
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    0 < (∑ i : Site4D Nc × CellNonTreeIdx, (toronCellMode Nc i) ^ 2) ∧
    (∀ a : ℝ, quadFormMat (nonTreeHessMat Nc a) (toronCellMode Nc) =
      (a / 8) * (∑ i : Site4D Nc × CellNonTreeIdx, (toronCellMode Nc i) ^ 2)) ∧
    quadFormMat (nonTreeHessMat Nc aBlockUV) (toronCellMode Nc) <
      3 * (∑ i : Site4D Nc × CellNonTreeIdx, (toronCellMode Nc i) ^ 2) := by
  have hsum_eq : (∑ i : Site4D Nc × CellNonTreeIdx, (toronCellMode Nc i) ^ 2) =
      8 * (Fintype.card (Site4D Nc) : ℝ) := by
    rw [← cellEnergySq_sum_eq_sntct]
    have hcell : ∀ x : Site4D Nc, cellEnergySq_sntct (toronCellMode Nc) x = 8 := fun x ↦ by
      unfold cellEnergySq_sntct
      simp_rw [cellVal_toronCellMode_eq_sntct, sum_bool4_sntct, Fintype.sum_bool, Fin.sum_univ_four]
      norm_num
    simp_rw [hcell, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hcard_pos : 0 < Fintype.card (Site4D Nc) :=
    Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩
  have hnorm_pos : 0 < (∑ i : Site4D Nc × CellNonTreeIdx, (toronCellMode Nc i) ^ 2) := by
    rw [hsum_eq]; positivity
  have hquad : ∀ a : ℝ, quadFormMat (nonTreeHessMat Nc a) (toronCellMode Nc) =
      (a / 8) * (∑ i : Site4D Nc × CellNonTreeIdx, (toronCellMode Nc i) ^ 2) := fun a ↦ by
    rw [quadFormMat_nonTreeHessMat_eq, hsum_eq]
    have hplaq0 : ∀ x : Site4D Nc,
        (∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl (toronCellMode Nc) x ξ pq.1.1 pq.1.2) ^ 2) = 0 := fun x ↦ by
      unfold cellPlaqCurl
      simp_rw [cellVal_toronCellMode_eq_sntct, sum_bool4_sntct, Fintype.sum_bool, sum_pq6_sntct]
      norm_num [shiftCellParity]
    have havg_val : ∀ (x : Site4D Nc) (μ : Fin 4),
        cellStapledAvg (toronCellMode Nc) (x, μ) = if μ = 0 then 1 else 0 := fun x μ ↦ by
      unfold cellStapledAvg
      have hfwd_indep : ∀ (y : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
          cellFwdTrans (toronCellMode Nc) y η σ =
            cellFwdTrans (toronCellMode Nc) x η σ := fun y η σ ↦ by
        unfold cellFwdTrans
        simp_rw [cellVal_toronCellMode_eq_sntct]
      have hpath_eq : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
          cellStapledPath (toronCellMode Nc) (x, μ) η σ =
            if μ = 0 then 1 else 0 := fun η hη σ ↦ by
        have hημ : η μ = false := (Finset.mem_filter.mp hη).2
        unfold cellStapledPath
        rw [hfwd_indep (shiftSite4D x μ) η σ, cellVal_toronCellMode_eq_sntct,
          cellVal_toronCellMode_eq_sntct]
        by_cases hμ0 : μ = 0
        · subst hμ0; simp [hημ]
        · simp [hμ0]
      have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      have hcard_face : (faceOffsets4D μ).card = 8 := by fin_cases μ <;> decide
      rw [Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ hpath_eq η hη σ]
      simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face, nsmul_eq_mul]
      split_ifs <;> norm_num
    simp_rw [hplaq0, havg_val, Fin.sum_univ_four]
    norm_num
    ring
  refine ⟨hnorm_pos, hquad, ?_⟩
  rw [hquad aBlockUV]
  have ha8 : aBlockUV = 8 := rfl
  rw [ha8]
  linarith

/-! ## Section 4 (`SNTCT4`): `sharpNonTreeCTRate`, `> 7 × 10⁹ ×` Upgrade, and `a = 0` Foil -/

/-- Explicit half-Demko–Moss–Smith decay rate on
    `[sharpNonTreeCoercivityConst a, sharpNonTreeUpperConst a]`. -/
def sharpNonTreeCTRate (a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * demkoMossSmithRate (sharpNonTreeCoercivityConst a) (sharpNonTreeUpperConst a)

private lemma sharpNonTree_lo_lt_hi_sntct {a : ℝ} (ha : 0 ≤ a) :
    sharpNonTreeCoercivityConst a < sharpNonTreeUpperConst a := by
  have hc : sharpNonTreeCoercivityConst a ≤ 1 / 364 := min_le_left _ _
  unfold sharpNonTreeUpperConst
  linarith

private lemma half_dms_cosh_cond_sntct {c_lo c_hi : ℝ}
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
    have h1 : Real.exp (2 * κ) = (Real.exp κ) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    have h2 : Real.exp (-(2 * κ)) = (Real.exp (-κ)) ^ 2 := by
      have hn : -(2 * κ) = -κ + -κ := by ring
      rw [hn, Real.exp_add, sq]
    have hprod : Real.exp κ * Real.exp (-κ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1, h2]
    nlinarith [hprod]
  have hcdiff_pos : 0 < c_hi - c_lo := sub_pos.mpr hlt
  have hsq_eq : (Real.cosh κ * (c_hi - c_lo)) ^ 2 = c_hi * (c_hi - c_lo) := by
    have h1 : 2 * (Real.cosh κ) ^ 2 = (c_hi + c_lo) / (c_hi - c_lo) + 1 := by
      linarith [hdouble_cosh, hcosh_2κ]
    have h2 : (c_hi + c_lo) / (c_hi - c_lo) + 1 = (2 * c_hi) / (c_hi - c_lo) := by
      field_simp [hcdiff_pos.ne']; ring
    rw [h2] at h1
    have h3 : (Real.cosh κ) ^ 2 * (c_hi - c_lo) = c_hi := by
      rw [eq_div_iff hcdiff_pos.ne'] at h1
      linarith
    calc (Real.cosh κ * (c_hi - c_lo)) ^ 2
        = ((Real.cosh κ) ^ 2 * (c_hi - c_lo)) * (c_hi - c_lo) := by ring
      _ = c_hi * (c_hi - c_lo) := by rw [h3]
  have hsq_le : (Real.cosh κ * (c_hi - c_lo)) ^ 2 ≤ c_hi ^ 2 := by
    rw [hsq_eq]; nlinarith
  have hprod_nn : 0 ≤ Real.cosh κ * (c_hi - c_lo) :=
    mul_nonneg (by linarith [Real.one_le_cosh κ]) hcdiff_pos.le
  have hle_chi : Real.cosh κ * (c_hi - c_lo) ≤ c_hi := by
    nlinarith [sq_nonneg (c_hi - Real.cosh κ * (c_hi - c_lo)), hsq_le, hprod_nn]
  change (Real.cosh κ - 1) * (c_hi - c_lo) ≤ 2 * (c_lo - c_lo / 2)
  linarith

/-- **SNTCT4a (`sharpNonTreeCTRate_pos`):**
    `0 < sharpNonTreeCTRate a` for all `a > 0`. -/
theorem sharpNonTreeCTRate_pos {a : ℝ} (ha : 0 < a) :
    0 < sharpNonTreeCTRate a := by
  have hc_lo : 0 < sharpNonTreeCoercivityConst a := lt_min (by norm_num) (by linarith)
  have hlt := sharpNonTree_lo_lt_hi_sntct ha.le
  unfold sharpNonTreeCTRate
  exact mul_pos (by norm_num) (parity_reaches_demkoMossSmithRate hc_lo hlt).1

/-- **SNTCT4b (`sharpNonTreeCTRate_aBlockUV_ge`):**
    At `a = aBlockUV = 8`, `1 / 300 ≤ sharpNonTreeCTRate aBlockUV` and
    `7000000000 * nonTreeCTRate aBlockUV < sharpNonTreeCTRate aBlockUV` (`> 7 × 10⁹ ×` speedup). -/
theorem sharpNonTreeCTRate_aBlockUV_ge :
    (1 / 300 : ℝ) ≤ sharpNonTreeCTRate aBlockUV ∧
    7000000000 * nonTreeCTRate aBlockUV < sharpNonTreeCTRate aBlockUV := by
  have ha8 : aBlockUV = 8 := rfl
  have hclo : sharpNonTreeCoercivityConst aBlockUV = 1 / 364 := by
    rw [ha8]; unfold sharpNonTreeCoercivityConst; norm_num
  have hchi : sharpNonTreeUpperConst aBlockUV = 224 := by
    rw [ha8]; unfold sharpNonTreeUpperConst; norm_num
  let u := Real.sqrt 224
  let v := Real.sqrt (1 / 364 : ℝ)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by norm_num)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by norm_num)
  have huv_lt : v < u := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsub_pos : 0 < u - v := sub_pos.mpr huv_lt
  have hadd_pos : 0 < u + v := add_pos hu_pos hv_pos
  let q := (u + v) / (u - v)
  have hq_pos : 0 < q := div_pos hadd_pos hsub_pos
  -- `1 - q⁻¹ ≤ log q` from `Real.add_one_le_exp (-(1 - q⁻¹))`
  have hlog_lb : 1 - q⁻¹ ≤ Real.log q := by
    have h1 : q⁻¹ ≤ (Real.exp (1 - q⁻¹))⁻¹ := by
      have hle := Real.add_one_le_exp (-(1 - q⁻¹))
      rw [Real.exp_neg] at hle
      linarith
    have hexp_pos := Real.exp_pos (1 - q⁻¹)
    have hmul1 : q * (Real.exp (1 - q⁻¹))⁻¹ * Real.exp (1 - q⁻¹) = q := by
      field_simp [hexp_pos.ne']
    have hmul2 : q * q⁻¹ * Real.exp (1 - q⁻¹) = Real.exp (1 - q⁻¹) := by
      rw [mul_inv_cancel₀ hq_pos.ne', one_mul]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 hq_pos.le) hexp_pos.le
    rw [hmul2, hmul1] at hm
    exact (Real.le_log_iff_exp_le hq_pos).mpr hm
  have h1mq : 1 - q⁻¹ = (2 * v) / (u + v) := by
    dsimp [q]; field_simp [hsub_pos.ne', hadd_pos.ne']; ring
  -- `u ≤ 286 * v` since `224 ≤ 286 ^ 2 * (1 / 364)` (`81536 ≤ 81796`)
  have hu_le_286v : u ≤ 286 * v := by
    have hsq : u ^ 2 ≤ (286 * v) ^ 2 := by
      have hu2 : u ^ 2 = 224 := Real.sq_sqrt (by norm_num)
      have hv2 : v ^ 2 = 1 / 364 := Real.sq_sqrt (by norm_num)
      rw [mul_pow, hu2, hv2]; norm_num
    nlinarith [sq_nonneg (286 * v - u), hsq, hu_pos, hv_pos]
  have hsharp_ge : (1 / 300 : ℝ) ≤ sharpNonTreeCTRate aBlockUV := by
    unfold sharpNonTreeCTRate demkoMossSmithRate
    rw [hclo, hchi]
    change (1 / 300 : ℝ) ≤ (1 / 2 : ℝ) * Real.log q
    have hhalf_lb : (1 / 2 : ℝ) * ((2 * v) / (u + v)) ≤ (1 / 2 : ℝ) * Real.log q := by
      rw [← h1mq]; linarith
    have hv_div : (1 / 300 : ℝ) ≤ (1 / 2 : ℝ) * ((2 * v) / (u + v)) := by
      have hrewrite : (1 / 2 : ℝ) * ((2 * v) / (u + v)) = v / (u + v) := by ring
      rw [hrewrite, le_div_iff₀ hadd_pos]
      linarith
    exact hv_div.trans hhalf_lb
  have hlegacy_le : nonTreeCTRate aBlockUV ≤ (1 / 46208 : ℝ) / (2 * (3969 * 6272)) := by
    rw [ha8]
    unfold nonTreeCTRate nonTreeCoercivityConst nonTreeOffDiagCap nonTreeUpperConst
    have hmin : min (1 / 46208 : ℝ) (8 / 32) = 1 / 46208 := by norm_num
    have hup : (3072 : ℝ) + 400 * 8 = 6272 := by norm_num
    rw [hmin, hup]
    exact log_one_add_le_self_sntct (by norm_num)
  exact ⟨hsharp_ge, by linarith⟩

private lemma psd_mulVec_eq_zero_of_quadFormMat_eq_zero_sntct
    {I : Type*} [Fintype I]
    (H : Matrix I I ℝ) (hsym : ∀ i j : I, H i j = H j i)
    (hpsd : ∀ w : I → ℝ, 0 ≤ quadFormMat H w)
    {φ0 : I → ℝ} (hq0 : quadFormMat H φ0 = 0) :
    H.mulVec φ0 = 0 := by
  classical
  funext k
  by_contra hne
  let g : ℝ := (H.mulVec φ0) k
  have hg_ne : g ≠ 0 := hne
  let d : ℝ := H k k
  let e1 : I → ℝ := Pi.single k 1
  have hd_nn : 0 ≤ d := by
    have hp := hpsd e1
    have h1 : quadFormMat H e1 = d := by
      unfold quadFormMat
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp [e1, d]
        · intro j _ hj; simp [e1, hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro i _ hi; simp [e1, hi]
      · intro h; exact absurd (Finset.mem_univ k) h
    rwa [h1] at hp
  let t : ℝ := -g / (d + 1)
  let ek : I → ℝ := Pi.single k t
  have hquad_exp : quadFormMat H (φ0 + ek) =
      quadFormMat H φ0 + 2 * t * g + t ^ 2 * d := by
    unfold quadFormMat
    have hexp : ∀ i j : I,
        (φ0 + ek) i * H i j * (φ0 + ek) j =
          φ0 i * H i j * φ0 j +
          ek i * H i j * φ0 j +
          φ0 i * H i j * ek j +
          ek i * H i j * ek j := fun i j ↦ by
      simp only [Pi.add_apply]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hs1 : (∑ i : I, ∑ j : I, ek i * H i j * φ0 j) = t * g := by
      rw [Finset.sum_eq_single k]
      · simp [ek, g, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      · intro i _ hi; simp [ek, hi]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hs2 : (∑ i : I, ∑ j : I, φ0 i * H i j * ek j) = t * g := by
      rw [Finset.sum_comm, Finset.sum_eq_single k]
      · simp only [ek, Pi.single_eq_same, g, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsym i k]; ring
      · intro j _ hj; simp [ek, hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hs3 : (∑ i : I, ∑ j : I, ek i * H i j * ek j) = t ^ 2 * d := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp [ek, d]; ring
        · intro j _ hj; simp [ek, hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro i _ hi; simp [ek, hi]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hs1, hs2, hs3]; ring
  have hge0 := hpsd (φ0 + ek)
  rw [hquad_exp, hq0, zero_add] at hge0
  have hd1_pos : 0 < d + 1 := by linarith
  have hneg : 2 * t * g + t ^ 2 * d = -g ^ 2 * (d + 2) / (d + 1) ^ 2 := by
    dsimp [t]; field_simp [hd1_pos.ne']; ring
  rw [hneg] at hge0
  have hlt0 : -g ^ 2 * (d + 2) / (d + 1) ^ 2 < 0 := by
    have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg_ne
    have hnum : -g ^ 2 * (d + 2) < 0 := by nlinarith
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hd1_pos)
  linarith

/-- **SNTCT4c (`nonTreeHessMat_inv_sharp_decay`):**
    For all `a > 0` and every four-dimensional torus `Nc`, `IsUnit (nonTreeHessMat Nc a).det` and
    `|(nonTreeHessMat Nc a)⁻¹ i j| ≤ (2 / sharpNonTreeCoercivityConst a) *
      Real.exp (-sharpNonTreeCTRate a * cellInfDist Nc i j)`,
    while at `a = 0` `(nonTreeHessMat Nc 0).det = 0`. -/
theorem nonTreeHessMat_inv_sharp_decay
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    (nonTreeHessMat Nc 0).det = 0 ∧
    ∀ {a : ℝ}, 0 < a →
      IsUnit (nonTreeHessMat Nc a).det ∧
      ∀ i j : Site4D Nc × CellNonTreeIdx,
        |(nonTreeHessMat Nc a)⁻¹ i j| ≤
          (2 / sharpNonTreeCoercivityConst a) *
            Real.exp (-sharpNonTreeCTRate a * cellInfDist Nc i j) := by
  refine ⟨?_, fun {a} ha ↦ ?_⟩
  · -- `a = 0` singular determinant via `toronCellMode Nc`
    obtain ⟨hnorm_pos, hquad, _⟩ := toronCellMode_quadFormMat_eq_div_eight Nc
    have hq0 := hquad 0
    rw [zero_div, zero_mul] at hq0
    have hpsd : ∀ w, 0 ≤ quadFormMat (nonTreeHessMat Nc 0) w := fun w ↦ by
      rw [quadFormMat_nonTreeHessMat_eq]
      simp only [zero_mul, add_zero]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul0 := psd_mulVec_eq_zero_of_quadFormMat_eq_zero_sntct
      (nonTreeHessMat Nc 0) (nonTreeHessMat_symm_sntct 0) hpsd hq0
    have hφ0_ne : toronCellMode Nc ≠ 0 := fun hz ↦ by
      rw [hz] at hnorm_pos
      simp at hnorm_pos
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨toronCellMode Nc, hφ0_ne, hmul0⟩
  · obtain ⟨hd0, hdsym, hdtri⟩ := cellInfDistNat_props_sntct (Nc := Nc)
    have hc_lo : 0 < sharpNonTreeCoercivityConst a := lt_min (by norm_num) (by linarith)
    have hlt := sharpNonTree_lo_lt_hi_sntct ha.le
    have hκ_nn : 0 ≤ sharpNonTreeCTRate a := (sharpNonTreeCTRate_pos ha).le
    have hrange : ∀ p q, 1 < cellInfDistNat Nc p q → nonTreeHessMat Nc a p q = 0 :=
      fun p q hgt ↦ nonTreeHessMat_range_one a p q (by
        rw [cellInfDist_eq_natCast_sntct]; exact_mod_cast hgt)
    obtain ⟨hdet, hdec⟩ := symm_natDist_range_one_inv_exp_decay
      (cellInfDistNat Nc) hd0 hdsym hdtri (nonTreeHessMat Nc a)
      (nonTreeHessMat_symm_sntct a)
      (c_lo := sharpNonTreeCoercivityConst a) (c_hi := sharpNonTreeUpperConst a)
      (δ := sharpNonTreeCoercivityConst a / 2) (κ := sharpNonTreeCTRate a)
      hc_lo (half_pos hc_lo) (half_le_self hc_lo.le) hκ_nn
      (quadFormMat_nonTreeHessMat_ge_sharpCoercivity ha)
      (quadFormMat_nonTreeHessMat_le_sharpUpper ha.le)
      hrange (half_dms_cosh_cond_sntct hc_lo hlt)
    have hinv_eq : (1 : ℝ) / (sharpNonTreeCoercivityConst a / 2) =
        2 / sharpNonTreeCoercivityConst a := by field_simp [hc_lo.ne']
    exact ⟨hdet, fun i j ↦ by simpa [hinv_eq, cellInfDist_eq_natCast_sntct] using hdec i j⟩

/-- **SNTCT4d (`scaled_nonTreeHessMat_inv_sharp_decay`):**
    `Nc`-uniform inverse exponential decay for `(β • nonTreeHessMat Nc a)⁻¹` (`a > 0`, `β > 0`). -/
theorem scaled_nonTreeHessMat_inv_sharp_decay
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    IsUnit (β • nonTreeHessMat Nc a).det ∧
    ∀ i j : Site4D Nc × CellNonTreeIdx,
      |((β • nonTreeHessMat Nc a)⁻¹) i j| ≤
        (2 / (β * sharpNonTreeCoercivityConst a)) *
          Real.exp (-sharpNonTreeCTRate a * cellInfDist Nc i j) := by
  obtain ⟨hd0, hdsym, hdtri⟩ := cellInfDistNat_props_sntct (Nc := Nc)
  let Q := β • nonTreeHessMat Nc a
  have hc_lo : 0 < sharpNonTreeCoercivityConst a := lt_min (by norm_num) (by linarith)
  have hlt := sharpNonTree_lo_lt_hi_sntct ha.le
  have hco : ∀ v, (β * sharpNonTreeCoercivityConst a) * (∑ k, (v k) ^ 2) ≤ quadFormMat Q v :=
    fun v ↦ by
      dsimp [Q]; rw [quadFormMat_smul_sntct, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (quadFormMat_nonTreeHessMat_ge_sharpCoercivity ha v) hβ.le
  have hub : ∀ v, quadFormMat Q v ≤ (β * sharpNonTreeUpperConst a) * (∑ k, (v k) ^ 2) :=
    fun v ↦ by
      dsimp [Q]; rw [quadFormMat_smul_sntct, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (quadFormMat_nonTreeHessMat_le_sharpUpper ha.le v) hβ.le
  have hrange : ∀ p q, 1 < cellInfDistNat Nc p q → Q p q = 0 := fun p q hgt ↦ by
    simp [Q, nonTreeHessMat_range_one a p q (by
      rw [cellInfDist_eq_natCast_sntct]; exact_mod_cast hgt)]
  have hcond : (Real.cosh (sharpNonTreeCTRate a) - 1) *
      (β * sharpNonTreeUpperConst a - β * sharpNonTreeCoercivityConst a) ≤
      2 * (β * sharpNonTreeCoercivityConst a - (β * sharpNonTreeCoercivityConst a) / 2) := by
    have hm := mul_le_mul_of_nonneg_left (half_dms_cosh_cond_sntct hc_lo hlt) hβ.le
    have hl : (Real.cosh (sharpNonTreeCTRate a) - 1) *
        (β * sharpNonTreeUpperConst a - β * sharpNonTreeCoercivityConst a) =
        β * ((Real.cosh ((1 / 2 : ℝ) * demkoMossSmithRate
          (sharpNonTreeCoercivityConst a) (sharpNonTreeUpperConst a)) - 1) *
          (sharpNonTreeUpperConst a - sharpNonTreeCoercivityConst a)) := by
      unfold sharpNonTreeCTRate; ring
    have hr : 2 * (β * sharpNonTreeCoercivityConst a -
        (β * sharpNonTreeCoercivityConst a) / 2) =
        β * (2 * (sharpNonTreeCoercivityConst a - sharpNonTreeCoercivityConst a / 2)) := by
      ring
    rw [hl, hr]
    exact hm
  obtain ⟨hdet, hdec⟩ := symm_natDist_range_one_inv_exp_decay
    (cellInfDistNat Nc) hd0 hdsym hdtri Q
    (fun p q ↦ by simp [Q, nonTreeHessMat_symm_sntct a p q])
    (c_lo := β * sharpNonTreeCoercivityConst a)
    (c_hi := β * sharpNonTreeUpperConst a)
    (δ := (β * sharpNonTreeCoercivityConst a) / 2)
    (κ := sharpNonTreeCTRate a)
    (mul_pos hβ hc_lo) (half_pos (mul_pos hβ hc_lo))
    (half_le_self (mul_pos hβ hc_lo).le)
    (sharpNonTreeCTRate_pos ha).le hco hub hrange hcond
  have hinv_eq : (1 : ℝ) / ((β * sharpNonTreeCoercivityConst a) / 2) =
      2 / (β * sharpNonTreeCoercivityConst a) := by
    field_simp [(mul_pos hβ hc_lo).ne']
  exact ⟨hdet, fun i j ↦ by simpa [hinv_eq, cellInfDist_eq_natCast_sntct] using hdec i j⟩

/-! ## Section 5 (`SNTCT5`): Coarse Tree-Gauge Schur Matrix Sharp Off-Diagonal Decay -/

/-- Cyclic `ℓ^∞` distance on coarse torus sites `Site4D Nc`. -/
def coarseSiteInfDist (Nc : Fin 4 → ℕ) (x y : Site4D Nc) : ℝ :=
  ((Finset.univ.sup fun μ : Fin 4 ↦ cyclicCoordDist (Nc μ) (x μ).val (y μ).val : ℕ) : ℝ)

/-- `4 |Nc| × 49 |Nc|` linear stapled-average matrix on `Site4D Nc`. -/
def cellStapledMat (Nc : Fin 4 → ℕ) [DecidableEq (Site4D Nc)] :
    Matrix (Link4D Nc) (Site4D Nc × CellNonTreeIdx) ℝ :=
  Matrix.of fun ℓ i ↦ cellStapledCoeff Nc ℓ.1 ℓ.2 i

/-- `4 |Nc| × 4 |Nc|` coarse tree-gauge Schur matrix
    `a • 1 - a ^ 2 • (cellStapledMat Nc * (nonTreeHessMat Nc a)⁻¹ * (cellStapledMat Nc)ᵀ)`. -/
def sharpSchurCoarseMat (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a : ℝ) :
    Matrix (Link4D Nc) (Link4D Nc) ℝ :=
  a • (1 : Matrix (Link4D Nc) (Link4D Nc) ℝ) -
    (a ^ 2) • (cellStapledMat Nc * (nonTreeHessMat Nc a)⁻¹ * (cellStapledMat Nc)ᵀ)

private lemma cellStapledCoeff_row_l1_le_ten_sntct {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x : Site4D Nc) (μ : Fin 4) :
    (∑ i : Site4D Nc × CellNonTreeIdx, |cellStapledCoeff Nc x μ i|) ≤ 10 := by
  have hval_l1 : ∀ (y : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4),
      (∑ i : Site4D Nc × CellNonTreeIdx, |cellVal (Pi.single i 1) y ξ ρ|) ≤ 1 := fun y ξ ρ ↦ by
    unfold cellVal
    by_cases h : isCellTreeLink (ξ, ρ) = false
    · simp only [dite_eq_left h]
      rw [Finset.sum_eq_single (y, ⟨(ξ, ρ), h⟩)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [dite_eq_right h]
  have hcond_l1 : ∀ (b : Bool) (y : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4),
      (∑ i : Site4D Nc × CellNonTreeIdx,
        |bif b then cellVal (Pi.single i 1) y ξ ρ else 0|) ≤ 1 := fun b y ξ ρ ↦ by
    cases b
    · simp
    · exact hval_l1 y ξ ρ
  have hpath_l1 : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      (∑ i : Site4D Nc × CellNonTreeIdx, |cellStapledPath (Pi.single i 1) (x, μ) η σ|) ≤ 10 :=
    fun η σ ↦ by
      have hpt : ∀ i : Site4D Nc × CellNonTreeIdx,
          |cellStapledPath (Pi.single i 1) (x, μ) η σ| ≤
            |bif η (σ 0) then cellVal (Pi.single i 1) x (fun _ ↦ false) (σ 0) else 0| +
            |bif η (σ 1) then cellVal (Pi.single i 1) x (fwdMask1 η σ) (σ 1) else 0| +
            |bif η (σ 2) then cellVal (Pi.single i 1) x (fwdMask2 η σ) (σ 2) else 0| +
            |bif η (σ 3) then cellVal (Pi.single i 1) x (fwdMask3 η σ) (σ 3) else 0| +
            |cellVal (Pi.single i 1) x η μ| +
            |cellVal (Pi.single i 1) x (Function.update η μ true) μ| +
            |bif η (σ 0) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fun _ ↦ false) (σ 0)
              else 0| +
            |bif η (σ 1) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask1 η σ) (σ 1)
              else 0| +
            |bif η (σ 2) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask2 η σ) (σ 2)
              else 0| +
            |bif η (σ 3) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask3 η σ) (σ 3)
              else 0| := fun i ↦ by
        unfold cellStapledPath cellFwdTrans
        have abs_sub_le_loc : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v ↦ by
          simpa [sub_eq_add_neg] using abs_add_le u (-v)
        have t1 := abs_sub_le_loc
          ((bif η (σ 0) then cellVal (Pi.single i 1) x (fun _ ↦ false) (σ 0) else 0) +
            (bif η (σ 1) then cellVal (Pi.single i 1) x (fwdMask1 η σ) (σ 1) else 0) +
            (bif η (σ 2) then cellVal (Pi.single i 1) x (fwdMask2 η σ) (σ 2) else 0) +
            (bif η (σ 3) then cellVal (Pi.single i 1) x (fwdMask3 η σ) (σ 3) else 0) +
            (cellVal (Pi.single i 1) x η μ +
              cellVal (Pi.single i 1) x (Function.update η μ true) μ))
          ((bif η (σ 0) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fun _ ↦ false) (σ 0)
              else 0) +
            (bif η (σ 1) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask1 η σ) (σ 1)
              else 0) +
            (bif η (σ 2) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask2 η σ) (σ 2)
              else 0) +
            (bif η (σ 3) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask3 η σ) (σ 3)
              else 0))
        linarith [abs_add_le
            ((bif η (σ 0) then cellVal (Pi.single i 1) x (fun _ ↦ false) (σ 0) else 0) +
              (bif η (σ 1) then cellVal (Pi.single i 1) x (fwdMask1 η σ) (σ 1) else 0) +
              (bif η (σ 2) then cellVal (Pi.single i 1) x (fwdMask2 η σ) (σ 2) else 0) +
              (bif η (σ 3) then cellVal (Pi.single i 1) x (fwdMask3 η σ) (σ 3) else 0))
            (cellVal (Pi.single i 1) x η μ +
              cellVal (Pi.single i 1) x (Function.update η μ true) μ),
          abs_add_le
            ((bif η (σ 0) then cellVal (Pi.single i 1) x (fun _ ↦ false) (σ 0) else 0) +
              (bif η (σ 1) then cellVal (Pi.single i 1) x (fwdMask1 η σ) (σ 1) else 0) +
              (bif η (σ 2) then cellVal (Pi.single i 1) x (fwdMask2 η σ) (σ 2) else 0))
            (bif η (σ 3) then cellVal (Pi.single i 1) x (fwdMask3 η σ) (σ 3) else 0),
          abs_add_le
            ((bif η (σ 0) then cellVal (Pi.single i 1) x (fun _ ↦ false) (σ 0) else 0) +
              (bif η (σ 1) then cellVal (Pi.single i 1) x (fwdMask1 η σ) (σ 1) else 0))
            (bif η (σ 2) then cellVal (Pi.single i 1) x (fwdMask2 η σ) (σ 2) else 0),
          abs_add_le
            (bif η (σ 0) then cellVal (Pi.single i 1) x (fun _ ↦ false) (σ 0) else 0)
            (bif η (σ 1) then cellVal (Pi.single i 1) x (fwdMask1 η σ) (σ 1) else 0),
          abs_add_le
            (cellVal (Pi.single i 1) x η μ)
            (cellVal (Pi.single i 1) x (Function.update η μ true) μ),
          abs_add_le
            ((bif η (σ 0) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fun _ ↦ false) (σ 0)
                else 0) +
              (bif η (σ 1) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask1 η σ) (σ 1)
                else 0) +
              (bif η (σ 2) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask2 η σ) (σ 2)
                else 0))
            (bif η (σ 3) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask3 η σ) (σ 3)
              else 0),
          abs_add_le
            ((bif η (σ 0) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fun _ ↦ false) (σ 0)
                else 0) +
              (bif η (σ 1) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask1 η σ) (σ 1)
                else 0))
            (bif η (σ 2) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask2 η σ) (σ 2)
              else 0),
          abs_add_le
            (bif η (σ 0) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fun _ ↦ false) (σ 0)
              else 0)
            (bif η (σ 1) then cellVal (Pi.single i 1) (shiftSite4D x μ) (fwdMask1 η σ) (σ 1)
              else 0)]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
      simp only [Finset.sum_add_distrib] at hs
      linarith [hcond_l1 (η (σ 0)) x (fun _ ↦ false) (σ 0),
        hcond_l1 (η (σ 1)) x (fwdMask1 η σ) (σ 1),
        hcond_l1 (η (σ 2)) x (fwdMask2 η σ) (σ 2),
        hcond_l1 (η (σ 3)) x (fwdMask3 η σ) (σ 3),
        hval_l1 x η μ, hval_l1 x (Function.update η μ true) μ,
        hcond_l1 (η (σ 0)) (shiftSite4D x μ) (fun _ ↦ false) (σ 0),
        hcond_l1 (η (σ 1)) (shiftSite4D x μ) (fwdMask1 η σ) (σ 1),
        hcond_l1 (η (σ 2)) (shiftSite4D x μ) (fwdMask2 η σ) (σ 2),
        hcond_l1 (η (σ 3)) (shiftSite4D x μ) (fwdMask3 η σ) (σ 3)]
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hcard_face : (faceOffsets4D μ).card = 8 := by fin_cases μ <;> decide
  have habs_coeff : ∀ i : Site4D Nc × CellNonTreeIdx,
      |cellStapledCoeff Nc x μ i| ≤
        (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          |cellStapledPath (Pi.single i 1) (x, μ) η σ| := fun i ↦ by
    unfold cellStapledCoeff cellStapledAvg
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun η _ ↦ Finset.abs_sum_le_sum_abs _ _)
  calc (∑ i : Site4D Nc × CellNonTreeIdx, |cellStapledCoeff Nc x μ i|)
      ≤ (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          ∑ i : Site4D Nc × CellNonTreeIdx,
            |cellStapledPath (Pi.single i 1) (x, μ) η σ| := by
        have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ habs_coeff i
        rw [← Finset.mul_sum] at hs
        refine hs.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num))
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun η _ ↦ Finset.sum_comm
    _ ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), (10 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦ hpath_l1 η σ)
          (by norm_num)
    _ = 10 := by
        simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face, nsmul_eq_mul]
        norm_num

private lemma cellStapledCoeff_range_one_sntct {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x : Site4D Nc) (μ : Fin 4) (i : Site4D Nc × CellNonTreeIdx)
    (hne : cellStapledCoeff Nc x μ i ≠ 0) :
    coarseSiteInfDist Nc x i.1 ≤ 1 := by
  have hor : i.1 = x ∨ i.1 = shiftSite4D x μ := by
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    apply hne
    unfold cellStapledCoeff cellStapledAvg
    have hp0 : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
        cellStapledPath (Pi.single i 1) (x, μ) η σ = 0 := fun η _ σ ↦ by
      have hv0 : ∀ (y : Site4D Nc), y ≠ i.1 → ∀ (ζ : Fin 4 → Bool) (ν : Fin 4),
          cellVal (Pi.single i 1) y ζ ν = 0 := fun y hy ζ ν ↦ by
        unfold cellVal
        by_cases h : isCellTreeLink (ζ, ν) = false
        · rw [dite_eq_left h, Pi.single_eq_of_ne (fun heq ↦ hy (congrArg Prod.fst heq))]
        · exact dite_eq_right h
      have hfwd0 : ∀ (y : Site4D Nc), y ≠ i.1 →
          cellFwdTrans (Pi.single i 1) y η σ = 0 := fun y hy ↦ by
        unfold cellFwdTrans
        have hc : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
            (bif b then cellVal (Pi.single i 1) y ζ ν else 0) = 0 := fun b ζ ν ↦ by
          cases b
          · rfl
          · exact hv0 y hy ζ ν
        rw [hc, hc, hc, hc]; ring
      unfold cellStapledPath
      dsimp only
      rw [hfwd0 x (Ne.symm h1), hfwd0 (shiftSite4D x μ) (Ne.symm h2),
        hv0 x (Ne.symm h1) η μ, hv0 x (Ne.symm h1) (Function.update η μ true) μ]
      ring
    rw [Finset.sum_eq_zero fun η hη ↦ Finset.sum_eq_zero fun σ _ ↦ hp0 η hη σ, mul_zero]
  rcases hor with h_eq | h_sh
  · rw [← h_eq]
    unfold coarseSiteInfDist
    have h0 : (Finset.univ.sup fun ν : Fin 4 ↦
        cyclicCoordDist (Nc ν) (i.1 ν).val (i.1 ν).val) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun ν _ ↦ by
        unfold cyclicCoordDist; rw [Nat.dist_self]
        exact Nat.le_of_eq (min_eq_left (Nat.zero_le _)))
    rw [h0, Nat.cast_zero]; norm_num
  · rw [h_sh]
    unfold coarseSiteInfDist
    have hs : (Finset.univ.sup fun ν : Fin 4 ↦
        cyclicCoordDist (Nc ν) (x ν).val (shiftSite4D x μ ν).val) ≤ 1 :=
      Finset.sup_le fun ν _ ↦ by
        by_cases hν : ν = μ
        · subst hν
          simp only [shiftSite4D, Function.update_self]
          have hn_pos : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
          rcases eq_or_ne (Nc ν) 1 with h1 | hne1
          · have hv0 : (x ν).val = 0 := by have := ZMod.val_lt (x ν); omega
            have hv10 : (x ν + 1).val = 0 := by have := ZMod.val_lt (x ν + 1); omega
            rw [hv0, hv10]; unfold cyclicCoordDist; simp
          · have : Fact (1 < Nc ν) := ⟨by omega⟩
            by_cases hlast : (x ν).val + 1 = Nc ν
            · have hval : (x ν + 1).val = 0 := by
                rw [ZMod.val_add, ZMod.val_one, hlast, Nat.mod_self]
              rw [hval]; simp only [cyclicCoordDist, Nat.dist, min_def]; split_ifs <;> omega
            · have hval : (x ν + 1).val = (x ν).val + 1 := by
                rw [ZMod.val_add, ZMod.val_one,
                  Nat.mod_eq_of_lt (by have := ZMod.val_lt (x ν); omega)]
              rw [hval]; simp only [cyclicCoordDist, Nat.dist, min_def]; split_ifs <;> omega
        · simp only [shiftSite4D, Function.update_of_ne hν]
          unfold cyclicCoordDist; rw [Nat.dist_self]; simp
    exact_mod_cast hs

private lemma offDiag_schur_entry_eq_sntct {I J : Type*} [DecidableEq I] [Fintype J]
    (a : ℝ) (M : Matrix I J ℝ) (K : Matrix J J ℝ) {ℓ₁ ℓ₂ : I} (hne : ℓ₁ ≠ ℓ₂) :
    (a • (1 : Matrix I I ℝ) - (a ^ 2) • (M * K * Mᵀ)) ℓ₁ ℓ₂ =
      -(a ^ 2) * ∑ i : J, ∑ j : J, M ℓ₁ i * K i j * M ℓ₂ j := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  have hsum : (∑ j : J, (∑ i : J, M ℓ₁ i * K i j) * M ℓ₂ j) =
      ∑ i : J, ∑ j : J, M ℓ₁ i * K i j * M ℓ₂ j := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum]
  ring

/-- **SNTCT5 (`sharpSchurCoarseMat_offDiag_exp_decay`):**
    For all `a > 0`, every four-dimensional torus `Nc`, and all distinct coarse links
    `ℓ₁ ≠ ℓ₂ : Link4D Nc`:
    `|sharpSchurCoarseMat Nc a ℓ₁ ℓ₂| ≤
      (200 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) / sharpNonTreeCoercivityConst a) *
        Real.exp (-sharpNonTreeCTRate a * coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1)`. -/
theorem sharpSchurCoarseMat_offDiag_exp_decay
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 < a)
    {ℓ₁ ℓ₂ : Link4D Nc} (hne : ℓ₁ ≠ ℓ₂) :
    |sharpSchurCoarseMat Nc a ℓ₁ ℓ₂| ≤
      (200 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) / sharpNonTreeCoercivityConst a) *
        Real.exp (-sharpNonTreeCTRate a * coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1) := by
  obtain ⟨_, hinv_dec⟩ := nonTreeHessMat_inv_sharp_decay (Nc := Nc)
  obtain ⟨_, hdec⟩ := hinv_dec ha
  let κ := sharpNonTreeCTRate a
  let c_lo := sharpNonTreeCoercivityConst a
  have hκ_pos : 0 < κ := sharpNonTreeCTRate_pos ha
  have hc_pos : 0 < c_lo := lt_min (by norm_num) (by linarith)
  have hoff_eq : sharpSchurCoarseMat Nc a ℓ₁ ℓ₂ =
      -(a ^ 2) * ∑ i : Site4D Nc × CellNonTreeIdx, ∑ j : Site4D Nc × CellNonTreeIdx,
        cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i * ((nonTreeHessMat Nc a)⁻¹ i j) *
          cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j := by
    unfold sharpSchurCoarseMat
    have h := offDiag_schur_entry_eq_sntct a (cellStapledMat Nc) (nonTreeHessMat Nc a)⁻¹ hne
    simpa [cellStapledMat] using h
  let k₀ : CellNonTreeIdx := ⟨(fun _ ↦ true, 0), by decide⟩
  have hterm_bound : ∀ i j : Site4D Nc × CellNonTreeIdx,
      |cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i * ((nonTreeHessMat Nc a)⁻¹ i j) *
          cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j| ≤
        |cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i| * |cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j| *
          ((2 / c_lo) * Real.exp (2 * κ) *
            Real.exp (-κ * coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1)) := by
    intro i j
    by_cases hi0 : cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i = 0
    · simp [hi0]
    · by_cases hj0 : cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j = 0
      · simp [hj0]
      · have hd1 : cellInfDist Nc (ℓ₁.1, k₀) i ≤ 1 :=
          cellStapledCoeff_range_one_sntct ℓ₁.1 ℓ₁.2 i hi0
        have hd2 : cellInfDist Nc j (ℓ₂.1, k₀) ≤ 1 := by
          rw [(cellInfDist_pseudometric (Nc := Nc)).2.1]
          exact cellStapledCoeff_range_one_sntct ℓ₂.1 ℓ₂.2 j hj0
        have htri_1 : coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1 ≤
            cellInfDist Nc (ℓ₁.1, k₀) i + cellInfDist Nc i j +
              cellInfDist Nc j (ℓ₂.1, k₀) := by
          have ht1 := (cellInfDist_pseudometric (Nc := Nc)).2.2 (ℓ₁.1, k₀) i (ℓ₂.1, k₀)
          have ht2 := (cellInfDist_pseudometric (Nc := Nc)).2.2 i j (ℓ₂.1, k₀)
          change cellInfDist Nc (ℓ₁.1, k₀) (ℓ₂.1, k₀) ≤ _
          linarith
        have hexp_le : Real.exp (-κ * cellInfDist Nc i j) ≤
            Real.exp (2 * κ) * Real.exp (-κ * coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hdist_ge : coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1 - 2 ≤ cellInfDist Nc i j := by linarith
          nlinarith [hκ_pos]
        have hinv_ij : |(nonTreeHessMat Nc a)⁻¹ i j| ≤
            (2 / c_lo) * Real.exp (2 * κ) *
              Real.exp (-κ * coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1) := by
          have hd := hdec i j
          dsimp [κ, c_lo]
          calc |(nonTreeHessMat Nc a)⁻¹ i j|
              ≤ (2 / sharpNonTreeCoercivityConst a) *
                  Real.exp (-sharpNonTreeCTRate a * cellInfDist Nc i j) := hd
            _ ≤ (2 / c_lo) * (Real.exp (2 * κ) *
                  Real.exp (-κ * coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = (2 / c_lo) * Real.exp (2 * κ) *
                  Real.exp (-κ * coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1) := by ring
        rw [abs_mul, abs_mul]
        calc |cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i| * |(nonTreeHessMat Nc a)⁻¹ i j| *
                |cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j|
            = (|cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i| * |cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j|) *
                |(nonTreeHessMat Nc a)⁻¹ i j| := by ring
          _ ≤ (|cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i| * |cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j|) *
                ((2 / c_lo) * Real.exp (2 * κ) *
                  Real.exp (-κ * coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1)) :=
              mul_le_mul_of_nonneg_left hinv_ij (by positivity)
  let K := (2 / c_lo) * Real.exp (2 * κ) * Real.exp (-κ * coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hsum_le : |∑ i, ∑ j, cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i * ((nonTreeHessMat Nc a)⁻¹ i j) *
        cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j| ≤ 100 * K := by
    have h1 : |∑ i, ∑ j, cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i * ((nonTreeHessMat Nc a)⁻¹ i j) *
          cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j| ≤
        ∑ i, ∑ j, |cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i| * |cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j| * K := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_bound i j)
    have hfact : (∑ i, ∑ j,
          |cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i| * |cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j| * K) =
        ((∑ i, |cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i|) *
          (∑ j, |cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j|)) * K := by
      simp_rw [← Finset.sum_mul]
      rw [← Finset.sum_mul_sum]
    have hr1 := cellStapledCoeff_row_l1_le_ten_sntct ℓ₁.1 ℓ₁.2
    have hr2 := cellStapledCoeff_row_l1_le_ten_sntct ℓ₂.1 ℓ₂.2
    have hprod100 : (∑ i, |cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i|) *
        (∑ j, |cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j|) ≤ 100 := by
      have hnn1 : 0 ≤ ∑ i, |cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith
    exact h1.trans (by rw [hfact]; exact mul_le_mul_of_nonneg_right hprod100 hK_nn)
  rw [hoff_eq, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg a)]
  calc a ^ 2 * |∑ i, ∑ j, cellStapledCoeff Nc ℓ₁.1 ℓ₁.2 i * ((nonTreeHessMat Nc a)⁻¹ i j) *
          cellStapledCoeff Nc ℓ₂.1 ℓ₂.2 j|
      ≤ a ^ 2 * (100 * K) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg a)
    _ = (200 * a ^ 2 * Real.exp (2 * κ) / c_lo) *
          Real.exp (-κ * coarseSiteInfDist Nc ℓ₁.1 ℓ₂.1) := by
        dsimp [K]; ring

end

end Aperanton.SharpNonTreeCombesThomas4D
