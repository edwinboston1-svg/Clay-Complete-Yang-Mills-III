/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D

/-!
# The divided differences of a one-parameter curve of a coarse link are bounded

Namespace `Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D`.

## What it binds

The Frobenius norm `frobNorm` of a complex matrix with the bounds of the matrix exponential
(`exp_sub_exp_sub_linear_bound`, `frobNorm_exp_sub_one_le`), the entry sum `entrySum`, the
invariance of the Frobenius norm under a unitary factor (root 1052), and the one-parameter
subgroup `oneParam` of the matrix range of a compact connected simple Lie group.

## What it proves

* `entrySum_le_frobNorm`: the entry sum of a `d × d` matrix is at most `d²` times its
  Frobenius norm.
* `frobNorm_exp_sub_one_sub_self_le`: `‖exp A - 1 - A‖ ≤ 2 ‖A‖²` for `‖A‖ ≤ 1/2`.
* `exp_curve_divided_differences`: THE CURVE OF MATRICES. Let `E s` be unitary matrices with
  `E (s + τ) = E s · exp (τ X)` for all `s`, `τ`. For `τ > 0` with `τ ‖X‖ ≤ 1/2` there are
  matrices `A₊`, `A₋`, `A₂` with `E (s + τ) - E s = τ A₊`, `E (s - τ) - E s = τ A₋`,
  `A₊ + A₋ = τ A₂`, `‖A₊‖, ‖A₋‖ ≤ 2 ‖X‖` and `‖A₂‖ ≤ 4 ‖X‖²`.
* `oneParam_curve_divided_differences`: THE CURVE OF A COARSE LINK. For a member `v₀` of the
  matrix range and a tangent vector `X`, the curve `s ↦ v₀ · oneParam L X s` has, at every
  base point `s` and every step `τ > 0` with `τ ‖X‖ ≤ 1/2`, divided differences `A₊`, `A₋`,
  `A₂` as above, with the entry sums of `A₊`, `A₋` at most `d² · 2 ‖X‖`.

## How it is used

The second difference of the mean of a sum of local terms along a curve of coarse fields that
moves one coarse link (roots 2003, 2004 and 2006) asks the link
matrices of the curve to have divided differences with entry sums at most `e₁` and Frobenius
norms at most `f₁`, `f₁`, `f₂`. For the curve `V exp (s X)` of the link this module gives
`e₁ = 2 d² ‖X‖`, `f₁ = 2 ‖X‖` and `f₂ = 4 ‖X‖²`, for steps up to `1 / (2 ‖X‖)`.

## Its strength

Every dimension `d` and every matrix `X` for the curve of matrices; every compact connected
simple Lie group for the curve of a coarse link.
-/

set_option autoImplicit false

namespace Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D

noncomputable section

/-- The entry sum of a matrix is at most `d²` times its Frobenius norm. -/
theorem entrySum_le_frobNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    entrySum A ≤ (d : ℝ) ^ 2 * frobNorm A := by
  unfold entrySum
  calc ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, frobNorm A :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          matrix_entry_norm_le_frobNorm A i j
    _ = (d : ℝ) ^ 2 * frobNorm A := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
        ring

/-- The exponential minus its linear part, for a small matrix. -/
theorem frobNorm_exp_sub_one_sub_self_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : frobNorm A ≤ 1 / 2) :
    frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * frobNorm A ^ 2 := by
  have h := exp_sub_exp_sub_linear_bound A 0
  simp only [NormedSpace.exp_zero, sub_zero, frobNorm_zero, add_zero] at h
  have hexp : Real.exp (frobNorm A) ≤ 2 := exp_le_two_of_le_half hA
  have hA0 := frobNorm_nonneg A
  have hmul : frobNorm A * Real.exp (frobNorm A) * frobNorm A ≤ 2 * frobNorm A ^ 2 := by
    have h1 : frobNorm A * Real.exp (frobNorm A) ≤ 2 * frobNorm A := by nlinarith
    nlinarith
  exact h.trans hmul

/-- **The divided differences of a curve of unitary matrices that moves by a matrix
    exponential.** -/
theorem exp_curve_divided_differences {d : ℕ} (E : ℝ → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ)
    (hE : ∀ s τ : ℝ, (E (s + τ)).1 = (E s).1 * NormedSpace.exp (τ • X))
    (s τ : ℝ) (hτ : 0 < τ) (hX : τ * frobNorm X ≤ 1 / 2) :
    ∃ Ap Am A₂ : Matrix (Fin d) (Fin d) ℂ,
      (E (s + τ)).1 - (E s).1 = τ • Ap ∧ (E (s - τ)).1 - (E s).1 = τ • Am ∧
      Ap + Am = τ • A₂ ∧ frobNorm Ap ≤ 2 * frobNorm X ∧ frobNorm Am ≤ 2 * frobNorm X ∧
      frobNorm A₂ ≤ 4 * frobNorm X ^ 2 := by
  have hτi : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hX0 := frobNorm_nonneg X
  -- the two increments
  have hp : (E (s + τ)).1 - (E s).1 = (E s).1 * (NormedSpace.exp (τ • X) - 1) := by
    rw [hE s τ, Matrix.mul_sub, Matrix.mul_one]
  have hm : (E (s - τ)).1 - (E s).1 = (E s).1 * (NormedSpace.exp ((-τ) • X) - 1) := by
    have e : s - τ = s + (-τ) := by ring
    rw [e, hE s (-τ), Matrix.mul_sub, Matrix.mul_one]
  -- the norms of the two small matrices
  have hnp : frobNorm (τ • X) = τ * frobNorm X := by
    rw [frobNorm_smul, abs_of_pos hτ]
  have hnm : frobNorm ((-τ) • X) = τ * frobNorm X := by
    rw [frobNorm_smul, abs_neg, abs_of_pos hτ]
  have hP : frobNorm (NormedSpace.exp (τ • X) - 1) ≤ 2 * (τ * frobNorm X) := by
    have h := frobNorm_exp_sub_one_le (A := τ • X) (by rw [hnp]; exact hX)
    rwa [hnp] at h
  have hQ : frobNorm (NormedSpace.exp ((-τ) • X) - 1) ≤ 2 * (τ * frobNorm X) := by
    have h := frobNorm_exp_sub_one_le (A := (-τ) • X) (by rw [hnm]; exact hX)
    rwa [hnm] at h
  -- the sum of the two increments is of the second order
  have hPQ : frobNorm ((NormedSpace.exp (τ • X) - 1) + (NormedSpace.exp ((-τ) • X) - 1)) ≤
      4 * (τ * frobNorm X) ^ 2 := by
    have e : (NormedSpace.exp (τ • X) - 1) + (NormedSpace.exp ((-τ) • X) - 1) =
        (NormedSpace.exp (τ • X) - 1 - τ • X) +
          (NormedSpace.exp ((-τ) • X) - 1 - (-τ) • X) := by
      rw [neg_smul]
      abel
    rw [e]
    have h1 := frobNorm_exp_sub_one_sub_self_le (A := τ • X) (by rw [hnp]; exact hX)
    have h2 := frobNorm_exp_sub_one_sub_self_le (A := (-τ) • X) (by rw [hnm]; exact hX)
    rw [hnp] at h1
    rw [hnm] at h2
    have h3 := frobNorm_add_le (NormedSpace.exp (τ • X) - 1 - τ • X)
      (NormedSpace.exp ((-τ) • X) - 1 - (-τ) • X)
    linarith
  refine ⟨τ⁻¹ • ((E s).1 * (NormedSpace.exp (τ • X) - 1)),
    τ⁻¹ • ((E s).1 * (NormedSpace.exp ((-τ) • X) - 1)),
    τ⁻¹ • (τ⁻¹ • ((E s).1 * (NormedSpace.exp (τ • X) - 1)) +
      τ⁻¹ • ((E s).1 * (NormedSpace.exp ((-τ) • X) - 1))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
  · rw [hm, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
  · rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
  · rw [frobNorm_smul, abs_of_pos hτi, frobNorm_unitary_mul d (E s)]
    calc τ⁻¹ * frobNorm (NormedSpace.exp (τ • X) - 1)
        ≤ τ⁻¹ * (2 * (τ * frobNorm X)) := mul_le_mul_of_nonneg_left hP hτi.le
      _ = 2 * frobNorm X := by
          field_simp
  · rw [frobNorm_smul, abs_of_pos hτi, frobNorm_unitary_mul d (E s)]
    calc τ⁻¹ * frobNorm (NormedSpace.exp ((-τ) • X) - 1)
        ≤ τ⁻¹ * (2 * (τ * frobNorm X)) := mul_le_mul_of_nonneg_left hQ hτi.le
      _ = 2 * frobNorm X := by
          field_simp
  · have e : τ⁻¹ • ((E s).1 * (NormedSpace.exp (τ • X) - 1)) +
        τ⁻¹ • ((E s).1 * (NormedSpace.exp ((-τ) • X) - 1)) =
        τ⁻¹ • ((E s).1 * ((NormedSpace.exp (τ • X) - 1) +
          (NormedSpace.exp ((-τ) • X) - 1))) := by
      rw [← smul_add, ← Matrix.mul_add]
    rw [e, smul_smul, frobNorm_smul, abs_of_pos (mul_pos hτi hτi),
      frobNorm_unitary_mul d (E s)]
    calc τ⁻¹ * τ⁻¹ * frobNorm ((NormedSpace.exp (τ • X) - 1) +
          (NormedSpace.exp ((-τ) • X) - 1))
        ≤ τ⁻¹ * τ⁻¹ * (4 * (τ * frobNorm X) ^ 2) :=
          mul_le_mul_of_nonneg_left hPQ (mul_pos hτi hτi).le
      _ = 4 * frobNorm X ^ 2 := by
          field_simp

/-- **The divided differences of the one-parameter curve of a coarse link.** -/
theorem oneParam_curve_divided_differences
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (v₀ : carrierRange L) (X : rangeTangent L)
    (s τ : ℝ) (hτ : 0 < τ) (hX : τ * frobNorm X.1 ≤ 1 / 2) :
    ∃ Ap Am A₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      (v₀ * oneParam L X (s + τ)).1.1 - (v₀ * oneParam L X s).1.1 = τ • Ap ∧
      (v₀ * oneParam L X (s - τ)).1.1 - (v₀ * oneParam L X s).1.1 = τ • Am ∧
      Ap + Am = τ • A₂ ∧
      entrySum Ap ≤ (L.repDim : ℝ) ^ 2 * (2 * frobNorm X.1) ∧
      entrySum Am ≤ (L.repDim : ℝ) ^ 2 * (2 * frobNorm X.1) ∧
      frobNorm Ap ≤ 2 * frobNorm X.1 ∧ frobNorm Am ≤ 2 * frobNorm X.1 ∧
      frobNorm A₂ ≤ 4 * frobNorm X.1 ^ 2 := by
  have hE : ∀ s τ : ℝ, ((v₀ * oneParam L X (s + τ)).1).1 =
      ((v₀ * oneParam L X s).1).1 * NormedSpace.exp (τ • X.1) := by
    intro s τ
    rw [oneParam_add, ← mul_assoc]
    rfl
  obtain ⟨Ap, Am, A₂, h1, h2, h3, h4, h5, h6⟩ :=
    exp_curve_divided_differences (fun s ↦ (v₀ * oneParam L X s).1) X.1 hE s τ hτ hX
  have hd : (0 : ℝ) ≤ (L.repDim : ℝ) ^ 2 := by positivity
  exact ⟨Ap, Am, A₂, h1, h2, h3,
    (entrySum_le_frobNorm Ap).trans (mul_le_mul_of_nonneg_left h4 hd),
    (entrySum_le_frobNorm Am).trans (mul_le_mul_of_nonneg_left h5 hd), h4, h5, h6⟩

end

end Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
