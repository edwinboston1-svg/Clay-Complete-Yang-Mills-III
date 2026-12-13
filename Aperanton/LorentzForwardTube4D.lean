/-
  Aperanton/LorentzForwardTube4D.lean -- ΦΩΣΦΟΡΟΣ (`phosphoros`):
    Cartan `SO(3) · A · SO(3)` Decomposition of `ProperOrthochronousLorentz4`,
    Rest-Frame and Equal-Time Lorentz Reductions, Single-Variable Coordinatewise
    Wick Uniqueness on `ForwardTubeSet m`, Complexified `(0, 1)` Boost Continuation
    from Euclidean `O(4)` to Relativistic `SO⁺(1, 3)`, Tempered Cone Boundary Values,
    and Two-Sided Massive Relativistic Källén–Lehmann Control.

  Serves: `DOCS/III-LORENTZ-FORWARD-TUBE-4D-THE-CARTAN-BOOST-AND-WIGHTMAN-BOUNDARY-PREREGISTRATION.md`,
          `STDLIB/scripts/lorentz_forward_tube_gate.sh`.
  Honest Scope Boundary (Law 51):
    Classical mathematical physics (Cartan decomposition of `SO⁺(1, 3)`, Bargmann–Hall–Wightman /
    Osterwalder–Schrader boost strip continuation, forward-tube identity theorem, and 4D massive
    Källén–Lehmann representation) carries `W = 0`; the claim is the complete kernel-verified
    Lean 4 build and two-sided controls. The 4D non-abelian continuum mass gap is not proved here.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
  No sorry, no axiom, no native_decide. -/
import Aperanton.ContinuumO4Restoration4D
import Aperanton.ClaySpecEuclideanModel4D
import Aperanton.ClaySpecTrivialCore4D
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.maxHeartbeats false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped ComplexConjugate FourierTransform

namespace Aperanton.LorentzForwardTube4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecEuclideanModel4D

noncomputable section

/-! ## Part 1. Spatial `SO(3)` Embedding, Cartan `K A K` Decomposition, and Lorentz Reductions (`P1`–`P2`) -/

/-- Block-diagonal `4 × 4` matrix `1 ⊕ M` acting trivially on coordinate `0` and by `M` on `1, 2, 3`. -/
def blockSO3Mat (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

@[simp]
lemma blockSO3Mat_zero_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    blockSO3Mat M 0 0 = 1 := rfl

@[simp]
lemma blockSO3Mat_zero_succ (M : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    blockSO3Mat M 0 j.succ = 0 := rfl

@[simp]
lemma blockSO3Mat_succ_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    blockSO3Mat M i.succ 0 = 0 := rfl

@[simp]
lemma blockSO3Mat_succ_succ (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    blockSO3Mat M i.succ j.succ = M i j := rfl

lemma blockSO3Mat_one : blockSO3Mat 1 = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockSO3Mat, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

lemma blockSO3Mat_transpose (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockSO3Mat M).transpose = blockSO3Mat M.transpose := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blockSO3Mat, Matrix.transpose_apply]

lemma blockSO3Mat_mul (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    blockSO3Mat (M₁ * M₂) = blockSO3Mat M₁ * blockSO3Mat M₂ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma blockSO3Mat_det (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockSO3Mat M).det = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : (blockSO3Mat M).submatrix Fin.succ Fin.succ = M := by
    ext i j
    rfl
  simp [hsub]

lemma blockSO3Mat_transpose_mul_eta (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockSO3Mat M).transpose * minkowskiEta4 = blockSO3Mat (-M.transpose) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, minkowskiEta4, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

lemma blockSO3Mat_neg_one : blockSO3Mat (-1) = minkowskiEta4 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [blockSO3Mat, minkowskiEta4, Matrix.diagonal_apply]
  · simp [blockSO3Mat, minkowskiEta4, Matrix.diagonal_apply, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _)]
  · simp [blockSO3Mat, minkowskiEta4, Matrix.diagonal_apply, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _)]
  · rename_i i' j'
    by_cases h : i' = j' <;>
      simp [h, blockSO3Mat, minkowskiEta4, Matrix.one_apply, Matrix.diagonal_apply]

lemma blockSO3Mat_metric {M : Matrix (Fin 3) (Fin 3) ℝ} (horth : M.transpose * M = 1) :
    (blockSO3Mat M).transpose * minkowskiEta4 * blockSO3Mat M = minkowskiEta4 := by
  rw [blockSO3Mat_transpose_mul_eta, ← blockSO3Mat_mul, neg_mul, horth, blockSO3Mat_neg_one]

lemma so3_mul_transpose (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1 * R.1.transpose = 1 := by
  have h : R.1 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := R.2.1
  rwa [Matrix.mem_orthogonalGroup_iff] at h

lemma so3_transpose_mul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1.transpose * R.1 = 1 := by
  have h : R.1 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := R.2.1
  rwa [Matrix.mem_orthogonalGroup_iff'] at h

lemma so3_det (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1.det = 1 := R.2.2

lemma mem_so3_of_mul_transpose_and_det {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : M * M.transpose = 1) (hdet : M.det = 1) :
    M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have ho : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rwa [Matrix.mem_orthogonalGroup_iff]
  exact ⟨ho, hdet⟩

/-- Inverse of an `SO(3)` element via matrix transpose. -/
def so3Inv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨R.1.transpose, mem_so3_of_mul_transpose_and_det
    (by simpa using so3_transpose_mul R)
    (by rw [Matrix.det_transpose, so3_det R])⟩

/-- Canonical embedding of `SO(3)` into `ProperOrthochronousLorentz4 = SO⁺(1, 3)`. -/
def blockSO3Lorentz (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ProperOrthochronousLorentz4 where
  mat := blockSO3Mat R.1
  invMat := blockSO3Mat R.1.transpose
  hmul_inv := by
    rw [← blockSO3Mat_mul, so3_mul_transpose R, blockSO3Mat_one]
  hinv_mul := by
    rw [← blockSO3Mat_mul, so3_transpose_mul R, blockSO3Mat_one]
  hmetric := blockSO3Mat_metric (so3_transpose_mul R)
  hdet := by rw [blockSO3Mat_det, so3_det R]
  hortho := le_rfl

/-- Canonical embedding of `SO(3)` into `Matrix.orthogonalGroup (Fin 4) ℝ = O(4)`. -/
def blockSO3Orthogonal (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨blockSO3Mat R.1, by
    rw [Matrix.mem_orthogonalGroup_iff, blockSO3Mat_transpose, ← blockSO3Mat_mul,
      so3_mul_transpose R, blockSO3Mat_one]⟩

lemma blockSO3Lorentz_one : blockSO3Lorentz 1 = 1 :=
  lorentz_ext_mat blockSO3Mat_one

lemma blockSO3Lorentz_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    blockSO3Lorentz (R₁ * R₂) = blockSO3Lorentz R₁ * blockSO3Lorentz R₂ :=
  lorentz_ext_mat (blockSO3Mat_mul R₁.1 R₂.1)

lemma blockSO3Lorentz_inv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (blockSO3Lorentz R)⁻¹ = blockSO3Lorentz (so3Inv R) :=
  lorentz_ext_mat rfl

/-- Spatial `SO(3)` Lorentz action and Euclidean `O(4)` action agree identically on `Spacetime4`. -/
theorem blockSO3Lorentz_mulVec_eq_orthogonal (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : Spacetime4) :
    Matrix.mulVec (blockSO3Lorentz R).mat v = Matrix.mulVec (blockSO3Orthogonal R).1 v := rfl

lemma blockSO3Mat_mulVec_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Spacetime4) :
    Matrix.mulVec (blockSO3Mat M) v 0 = v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma blockSO3Mat_mulVec_succ (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Spacetime4) (i : Fin 3) :
    Matrix.mulVec (blockSO3Mat M) v i.succ = Matrix.mulVec M (fun j ↦ v j.succ) i := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Explicit 3D Givens rotation in axes `(1, 2)` of `Fin 3`. -/
def givens12SO3 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, c, s; 0, -s, c],
    mem_so3_of_mul_transpose_and_det
      (by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hcs])
      (by
        rw [Matrix.det_fin_three]
        simp
        nlinarith [hcs])⟩

/-- Explicit 3D Givens rotation in axes `(0, 1)` of `Fin 3`. -/
def givens01SO3 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![c, s, 0; -s, c, 0; 0, 0, 1],
    mem_so3_of_mul_transpose_and_det
      (by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hcs])
      (by
        rw [Matrix.det_fin_three]
        simp
        nlinarith [hcs])⟩

/-- Every vector `v ∈ ℝ³` can be rotated by an explicit `R ∈ SO(3)` onto `(‖v‖, 0, 0)`. -/
theorem so3AlignAxis0 (v : Fin 3 → ℝ) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      Matrix.mulVec R.1 v = ![Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2), 0, 0] := by
  let r₂₃ : ℝ := Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2)
  have hr₂₃_sq : r₂₃ ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 := Real.sq_sqrt (by positivity)
  let c₁ : ℝ := if r₂₃ = 0 then 1 else v 1 / r₂₃
  let s₁ : ℝ := if r₂₃ = 0 then 0 else v 2 / r₂₃
  have hcs₁ : c₁ ^ 2 + s₁ ^ 2 = 1 := by
    by_cases h0 : r₂₃ = 0
    · simp [c₁, s₁, h0]
    · simp only [c₁, s₁, h0, ↓reduceIte]
      field_simp [h0]
      linarith [hr₂₃_sq]
  let G₁ := givens12SO3 c₁ s₁ hcs₁
  have hG₁ : Matrix.mulVec G₁.1 v = ![v 0, r₂₃, 0] := by
    ext i
    fin_cases i
    · dsimp [G₁, givens12SO3, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_three]
      dsimp
      ring
    · dsimp [G₁, givens12SO3, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_three]
      dsimp
      by_cases h0 : r₂₃ = 0
      · have hv12 : (v 1) ^ 2 + (v 2) ^ 2 = 0 := by
          have hsq := hr₂₃_sq
          rw [h0] at hsq
          linarith
        have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        simp [c₁, s₁, h0, hv1]
      · simp only [c₁, s₁, h0, ↓reduceIte]
        field_simp [h0]
        linarith [hr₂₃_sq]
    · dsimp [G₁, givens12SO3, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_three]
      dsimp
      by_cases h0 : r₂₃ = 0
      · have hv12 : (v 1) ^ 2 + (v 2) ^ 2 = 0 := by
          have hsq := hr₂₃_sq
          rw [h0] at hsq
          linarith
        have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        simp [c₁, s₁, h0, hv2]
      · simp only [c₁, s₁, h0, ↓reduceIte]
        field_simp [h0]
        ring
  let r : ℝ := Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)
  have hr_sq : r ^ 2 = (v 0) ^ 2 + r₂₃ ^ 2 := by
    have h1 : r ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := Real.sq_sqrt (by positivity)
    linarith [hr₂₃_sq, h1]
  let c₂ : ℝ := if r = 0 then 1 else v 0 / r
  let s₂ : ℝ := if r = 0 then 0 else r₂₃ / r
  have hcs₂ : c₂ ^ 2 + s₂ ^ 2 = 1 := by
    by_cases h0 : r = 0
    · simp [c₂, s₂, h0]
    · simp only [c₂, s₂, h0, ↓reduceIte]
      field_simp [h0]
      linarith [hr_sq]
  let G₂ := givens01SO3 c₂ s₂ hcs₂
  refine ⟨G₂ * G₁, ?_⟩
  change Matrix.mulVec (G₂.1 * G₁.1) v = ![r, 0, 0]
  rw [← Matrix.mulVec_mulVec, hG₁]
  ext i
  fin_cases i
  · dsimp [G₂, givens01SO3, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three]
    dsimp
    by_cases h0 : r = 0
    · have hv0 : v 0 = 0 := by
        have hsq := hr_sq
        rw [h0] at hsq
        nlinarith [sq_nonneg (v 0), sq_nonneg r₂₃]
      simp [c₂, s₂, h0, hv0]
    · simp only [c₂, s₂, h0, ↓reduceIte]
      field_simp [h0]
      linarith [hr_sq]
  · dsimp [G₂, givens01SO3, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three]
    dsimp
    by_cases h0 : r = 0
    · have hr23_0 : r₂₃ = 0 := by
        have hsq := hr_sq
        rw [h0] at hsq
        nlinarith [sq_nonneg (v 0), sq_nonneg r₂₃]
      simp [c₂, s₂, h0, hr23_0]
    · simp only [c₂, s₂, h0, ↓reduceIte]
      field_simp [h0]
      ring
  · dsimp [G₂, givens01SO3, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three]
    dsimp
    ring

/-- **CARTAN `K A K` DECOMPOSITION OF `ProperOrthochronousLorentz4` (`P1`):**
    Every `Λ ∈ SO⁺(1, 3)` decomposes explicitly as
    `blockSO3Lorentz R₁ * boost01 χ * blockSO3Lorentz R₂`
    with `R₁, R₂ ∈ SO(3)`, `0 ≤ χ`, and `Real.cosh χ = Λ.mat 0 0`. -/
theorem properOrthochronousLorentz4_eq_so3_boost01_so3 (Λ : ProperOrthochronousLorentz4) :
    ∃ (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (χ : ℝ),
      0 ≤ χ ∧ Real.cosh χ = Λ.mat 0 0 ∧
      Λ = blockSO3Lorentz R₁ * boost01 χ * blockSO3Lorentz R₂ := by
  let u : Fin 3 → ℝ := fun k ↦ Λ.mat k.succ 0
  have hcol := lorentz_col0_sq Λ
  have hortho := Λ.hortho
  have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = (Λ.mat 0 0) ^ 2 - 1 := by
    dsimp [u]
    linarith [hcol]
  let r : ℝ := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (Λ.mat 0 0) ^ 2 - 1 := by
    rw [Real.sq_sqrt (by positivity), hu_sq]
  let χ : ℝ := Real.arsinh r
  have hsinh : Real.sinh χ = r := Real.sinh_arsinh r
  have hχ_nonneg : 0 ≤ χ := by
    by_contra hlt
    rw [not_le] at hlt
    have hexp1 : Real.exp χ < 1 := Real.exp_lt_one_iff.mpr hlt
    have hexp2 : 1 < Real.exp (-χ) := Real.one_lt_exp_iff.mpr (by linarith)
    have hsneg : Real.sinh χ < 0 := by
      rw [Real.sinh_eq]
      linarith
    linarith [hr_nonneg, hsinh]
  have hcosh : Real.cosh χ = Λ.mat 0 0 := by
    rw [Real.cosh_arsinh]
    have h1 : 1 + r ^ 2 = (Λ.mat 0 0) ^ 2 := by linarith [hr_sq]
    rw [h1, Real.sqrt_sq (by linarith)]
  obtain ⟨G₁, hG₁⟩ := so3AlignAxis0 u
  have hG₁_sinh : Matrix.mulVec G₁.1 u = ![Real.sinh χ, 0, 0] := by
    rw [hG₁, hsinh]
  let L₁ : ProperOrthochronousLorentz4 := blockSO3Lorentz G₁ * Λ
  have hL₁_00 : L₁.mat 0 0 = Real.cosh χ := by
    change ∑ k : Fin 4, blockSO3Mat G₁.1 0 k * Λ.mat k 0 = Real.cosh χ
    rw [Fin.sum_univ_succ]
    simp [hcosh]
  have hL₁_succ0 : ∀ i : Fin 3, L₁.mat i.succ 0 = (![Real.sinh χ, 0, 0] : Fin 3 → ℝ) i := by
    intro i
    have hmul : L₁.mat i.succ 0 = Matrix.mulVec G₁.1 u i := by
      change ∑ k : Fin 4, blockSO3Mat G₁.1 i.succ k * Λ.mat k 0 = ∑ k : Fin 3, G₁.1 i k * u k
      rw [Fin.sum_univ_succ]
      simp [u]
    rw [hmul, hG₁_sinh]
  let M : ProperOrthochronousLorentz4 := boost01 (-χ) * L₁
  have hM_00 : M.mat 0 0 = 1 := by
    change ∑ k : Fin 4, boost01Mat (-χ) 0 k * L₁.mat k 0 = 1
    rw [Fin.sum_univ_four]
    have h10 : L₁.mat 1 0 = Real.sinh χ := hL₁_succ0 0
    have h20 : L₁.mat 2 0 = 0 := hL₁_succ0 1
    have h30 : L₁.mat 3 0 = 0 := hL₁_succ0 2
    dsimp [boost01Mat]
    rw [Real.cosh_neg, Real.sinh_neg, hL₁_00, h10, h20, h30]
    linarith [Real.cosh_sq_sub_sinh_sq χ]
  have hM_10 : M.mat 1 0 = 0 := by
    change ∑ k : Fin 4, boost01Mat (-χ) 1 k * L₁.mat k 0 = 0
    rw [Fin.sum_univ_four]
    have h10 : L₁.mat 1 0 = Real.sinh χ := hL₁_succ0 0
    have h20 : L₁.mat 2 0 = 0 := hL₁_succ0 1
    have h30 : L₁.mat 3 0 = 0 := hL₁_succ0 2
    dsimp [boost01Mat]
    rw [Real.cosh_neg, Real.sinh_neg, hL₁_00, h10, h20, h30]
    ring
  have hM_20 : M.mat 2 0 = 0 := by
    change ∑ k : Fin 4, boost01Mat (-χ) 2 k * L₁.mat k 0 = 0
    have h20 : L₁.mat 2 0 = 0 := hL₁_succ0 1
    simp [boost01Mat, Fin.sum_univ_four, h20]
  have hM_30 : M.mat 3 0 = 0 := by
    change ∑ k : Fin 4, boost01Mat (-χ) 3 k * L₁.mat k 0 = 0
    have h30 : L₁.mat 3 0 = 0 := hL₁_succ0 2
    simp [boost01Mat, Fin.sum_univ_four, h30]
  have hrowM := lorentz_row0_sq M
  rw [hM_00] at hrowM
  have hM_01 : M.mat 0 1 = 0 := by
    nlinarith [sq_nonneg (M.mat 0 1), sq_nonneg (M.mat 0 2), sq_nonneg (M.mat 0 3)]
  have hM_02 : M.mat 0 2 = 0 := by
    nlinarith [sq_nonneg (M.mat 0 1), sq_nonneg (M.mat 0 2), sq_nonneg (M.mat 0 3)]
  have hM_03 : M.mat 0 3 = 0 := by
    nlinarith [sq_nonneg (M.mat 0 1), sq_nonneg (M.mat 0 2), sq_nonneg (M.mat 0 3)]
  let R₂_mat : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ M.mat i.succ j.succ
  have hM_eq_block : M.mat = blockSO3Mat R₂_mat := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact hM_00
    · rename_i j'
      fin_cases j'
      · exact hM_01
      · exact hM_02
      · exact hM_03
    · rename_i i'
      fin_cases i'
      · exact hM_10
      · exact hM_20
      · exact hM_30
    · rfl
  have hR₂_orth_left : R₂_mat.transpose * R₂_mat = 1 := by
    have hm := M.hmetric
    rw [hM_eq_block, blockSO3Mat_transpose_mul_eta, ← blockSO3Mat_mul, neg_mul] at hm
    ext i j
    have hij := congrFun (congrFun hm i.succ) j.succ
    simp only [blockSO3Mat_succ_succ, Matrix.neg_apply, minkowskiEta4, Matrix.diagonal_apply,
      Fin.succ_inj, Fin.succ_ne_zero, ↓reduceIte, Matrix.one_apply] at hij ⊢
    split_ifs at hij ⊢ <;> linarith
  have hR₂_orth : R₂_mat ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    exact hR₂_orth_left
  have hR₂_det : R₂_mat.det = 1 := by
    have hd := M.hdet
    rw [hM_eq_block, blockSO3Mat_det] at hd
    exact hd
  let R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨R₂_mat, ⟨hR₂_orth, hR₂_det⟩⟩
  have hM_eq : M = blockSO3Lorentz R₂ := lorentz_ext_mat hM_eq_block
  refine ⟨so3Inv G₁, R₂, χ, hχ_nonneg, hcosh, ?_⟩
  have hboost_inv : (boost01 (-χ))⁻¹ = boost01 χ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← boost01_add, neg_add_cancel]
    exact lorentz_ext_mat boost01Mat_zero
  calc Λ = (blockSO3Lorentz G₁)⁻¹ * L₁ := by simp [L₁]
    _ = (blockSO3Lorentz G₁)⁻¹ * ((boost01 (-χ))⁻¹ * M) := by simp [M]
    _ = blockSO3Lorentz (so3Inv G₁) * (boost01 χ * blockSO3Lorentz R₂) := by
        rw [blockSO3Lorentz_inv, hboost_inv, hM_eq]
    _ = blockSO3Lorentz (so3Inv G₁) * boost01 χ * blockSO3Lorentz R₂ :=
        (mul_assoc _ _ _).symm

/-- **REST-FRAME TIME-AXIS REDUCTION OF `ForwardCone4D` (`P2a`):**
    Every `y ∈ ForwardCone4D` is the image under an explicit `Λ ∈ SO⁺(1, 3)` of
    `![properTime4D y, 0, 0, 0]`. -/
theorem forwardCone4D_eq_lorentz_timeAxis {y : Spacetime4} (hy : y ∈ ForwardCone4D) :
    ∃ Λ : ProperOrthochronousLorentz4,
      Matrix.mulVec Λ.mat ![properTime4D y, 0, 0, 0] = y := by
  rcases hy with ⟨hy0, hysq⟩
  let τ : ℝ := properTime4D y
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hysq
  have hτ_sq : τ ^ 2 = (y 0) ^ 2 - (y 1) ^ 2 - (y 2) ^ 2 - (y 3) ^ 2 := by
    dsimp [τ, properTime4D]
    rw [Real.sq_sqrt hysq.le, minkowskiSq4]
  let u : Fin 3 → ℝ := fun k ↦ y k.succ
  obtain ⟨R, hR⟩ := so3AlignAxis0 u
  let s : ℝ := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)
  have hs_sq : s ^ 2 = (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 := by
    dsimp [s, u]
    rw [Real.sq_sqrt (by positivity)]
  let χ : ℝ := Real.arsinh (s / τ)
  have hsinh : Real.sinh χ = s / τ := Real.sinh_arsinh _
  have hcosh : Real.cosh χ = y 0 / τ := by
    rw [Real.cosh_arsinh]
    have h1 : 1 + (s / τ) ^ 2 = (y 0 / τ) ^ 2 := by
      field_simp [hτ_pos.ne']
      linarith [hτ_sq, hs_sq]
    rw [h1, Real.sqrt_sq (div_pos hy0 hτ_pos).le]
  refine ⟨blockSO3Lorentz (so3Inv R) * boost01 χ, ?_⟩
  have hboost_vec : Matrix.mulVec (boost01 χ).mat ![τ, 0, 0, 0] = ![y 0, s, 0, 0] := by
    ext μ
    fin_cases μ
    · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hcosh, hτ_pos.ne']
    · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hsinh, hτ_pos.ne']
    · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hR_inv : Matrix.mulVec (so3Inv R).1 ![s, 0, 0] = u := by
    calc Matrix.mulVec (so3Inv R).1 ![s, 0, 0]
        = Matrix.mulVec R.1.transpose (Matrix.mulVec R.1 u) := by rw [hR]; rfl
      _ = Matrix.mulVec (R.1.transpose * R.1) u := Matrix.mulVec_mulVec _ _ _
      _ = u := by rw [so3_transpose_mul R, Matrix.one_mulVec]
  change Matrix.mulVec ((blockSO3Lorentz (so3Inv R)).mat * (boost01 χ).mat) ![τ, 0, 0, 0] = y
  rw [← Matrix.mulVec_mulVec, hboost_vec]
  ext μ
  cases μ using Fin.cases with
  | zero =>
    dsimp [blockSO3Lorentz]
    rw [blockSO3Mat_mulVec_zero]
    rfl
  | succ i =>
    dsimp [blockSO3Lorentz]
    rw [blockSO3Mat_mulVec_succ]
    have htail : (fun j : Fin 3 ↦ (![y 0, s, 0, 0] : Spacetime4) j.succ) = ![s, 0, 0] := by
      ext j
      fin_cases j <;> rfl
    rw [htail]
    exact congrFun hR_inv i

/-- **EQUAL-TIME SPATIAL-AXIS REDUCTION OF SPACELIKE VECTORS (`P2b`):**
    Every spacelike `v : Spacetime4` (`minkowskiSq4 v < 0`) is mapped by an explicit
    `Λ ∈ SO⁺(1, 3)` to `![0, Real.sqrt (-minkowskiSq4 v), 0, 0]`. -/
theorem spacelike_eq_lorentz_spatial_axis1 {v : Spacetime4} (hv : minkowskiSq4 v < 0) :
    ∃ Λ : ProperOrthochronousLorentz4,
      Matrix.mulVec Λ.mat v = ![0, Real.sqrt (-minkowskiSq4 v), 0, 0] := by
  let r : ℝ := Real.sqrt (-minkowskiSq4 v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hv)
  have hr_sq : r ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 - (v 0) ^ 2 := by
    dsimp [r]
    rw [Real.sq_sqrt (neg_pos.mpr hv).le, minkowskiSq4]
    ring
  let u : Fin 3 → ℝ := fun k ↦ v k.succ
  obtain ⟨R, hR⟩ := so3AlignAxis0 u
  let s : ℝ := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)
  have hs_sq : s ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
    dsimp [s, u]
    rw [Real.sq_sqrt (by positivity)]
  have hs_pos : 0 < s := by
    have h1 : 0 < s ^ 2 := by nlinarith [hr_pos, hr_sq, hs_sq, sq_nonneg (v 0)]
    nlinarith [Real.sqrt_nonneg ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)]
  let χ : ℝ := -Real.arsinh (v 0 / r)
  have hsinh : Real.sinh χ = -(v 0 / r) := by
    simp [χ, Real.sinh_neg, Real.sinh_arsinh]
  have hcosh : Real.cosh χ = s / r := by
    simp only [χ, Real.cosh_neg, Real.cosh_arsinh]
    have h1 : 1 + (v 0 / r) ^ 2 = (s / r) ^ 2 := by
      field_simp [hr_pos.ne']
      linarith [hr_sq, hs_sq]
    rw [h1, Real.sqrt_sq (div_pos hs_pos hr_pos).le]
  refine ⟨boost01 χ * blockSO3Lorentz R, ?_⟩
  have hRv : Matrix.mulVec (blockSO3Lorentz R).mat v = ![v 0, s, 0, 0] := by
    ext μ
    cases μ using Fin.cases with
    | zero =>
      dsimp [blockSO3Lorentz]
      rw [blockSO3Mat_mulVec_zero]
    | succ i =>
      dsimp [blockSO3Lorentz]
      rw [blockSO3Mat_mulVec_succ]
      have h1 := congrFun hR i
      fin_cases i <;> simpa [s] using h1
  change Matrix.mulVec ((boost01 χ).mat * (blockSO3Lorentz R).mat) v = ![0, r, 0, 0]
  rw [← Matrix.mulVec_mulVec, hRv]
  ext μ
  fin_cases μ
  · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hcosh, hsinh]
    ring
  · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hcosh, hsinh]
    field_simp [hr_pos.ne']
    linarith [hr_sq, hs_sq]
  · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-! ## Part 2. Forward-Tube Geometry, 1-Variable Wick Uniqueness, and `O(4)`-to-`SO⁺(1, 3)` Boost Continuation (`P3`–`P4`) -/

/-- Open relativistic forward tube `𝒯_m = {ζ : Fin m → Fin 4 → ℂ | ∀ j, imVec4 (ζ j) ∈ ForwardCone4D}`. -/
def ForwardTubeSet (m : ℕ) : Set (Fin m → Fin 4 → ℂ) :=
  {ζ | ∀ j : Fin m, imVec4 (ζ j) ∈ ForwardCone4D}

lemma continuous_minkowskiSq4 : Continuous minkowskiSq4 := by
  unfold minkowskiSq4
  fun_prop

lemma isOpen_forwardCone4D : IsOpen ForwardCone4D :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const continuous_minkowskiSq4)

lemma continuous_imVec4 : Continuous imVec4 := by
  unfold imVec4
  exact continuous_pi fun μ ↦ Complex.continuous_im.comp (continuous_apply μ)

lemma isOpen_forwardTubeSet (m : ℕ) : IsOpen (ForwardTubeSet m) := by
  have heq : ForwardTubeSet m = ⋂ j : Fin m, (fun ζ : Fin m → Fin 4 → ℂ ↦ imVec4 (ζ j)) ⁻¹' ForwardCone4D := by
    ext ζ
    simp [ForwardTubeSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_forwardCone4D.preimage (continuous_imVec4.comp (continuous_apply j))

lemma convex_forwardCone4D : Convex ℝ ForwardCone4D := by
  intro y hy z hz a b ha hb hab
  have hy_cl : y ∈ ClosedForwardCone4D := ⟨hy.1.le, hy.2.le⟩
  have hz_cl : z ∈ ClosedForwardCone4D := ⟨hz.1.le, hz.2.le⟩
  have hay : a • y ∈ ClosedForwardCone4D := by
    refine ⟨mul_nonneg ha hy.1.le, ?_⟩
    have hsq : minkowskiSq4 (a • y) = a ^ 2 * minkowskiSq4 y := by
      unfold minkowskiSq4; dsimp; ring
    rw [hsq]
    exact mul_nonneg (sq_nonneg a) hy.2.le
  have hbz : b • z ∈ ClosedForwardCone4D := by
    refine ⟨mul_nonneg hb hz.1.le, ?_⟩
    have hsq : minkowskiSq4 (b • z) = b ^ 2 * minkowskiSq4 z := by
      unfold minkowskiSq4; dsimp; ring
    rw [hsq]
    exact mul_nonneg (sq_nonneg b) hz.2.le
  have h0_pos : 0 < (a • y + b • z) 0 := by
    change 0 < a * y 0 + b * z 0
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      linarith [hy.1, hz.1]
    · nlinarith [hy.1, hz.1, hb]
  have hpt_pos : 0 < properTime4D (a • y + b • z) := by
    have hge := properTime4D_add_ge hay hbz
    rw [properTime4D_smul ha hy_cl, properTime4D_smul hb hz_cl] at hge
    have hpty : 0 < properTime4D y := Real.sqrt_pos.mpr hy.2
    have hptz : 0 < properTime4D z := Real.sqrt_pos.mpr hz.2
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      linarith
    · nlinarith
  refine ⟨h0_pos, ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have h0 : properTime4D (a • y + b • z) = 0 := Real.sqrt_eq_zero_of_nonpos hle
  linarith

/-- Reverse Cauchy–Schwarz damping bound: `properTime4D p * properTime4D y ≤ minkowskiInner4 p y`
    on `ClosedForwardCone4D × ClosedForwardCone4D`. -/
theorem minkowskiInner4_ge_properTime_mul {p y : Spacetime4}
    (hp : p ∈ ClosedForwardCone4D) (hy : y ∈ ClosedForwardCone4D) :
    properTime4D p * properTime4D y ≤ minkowskiInner4 p y := by
  have hadd := properTime4D_add_ge hp hy
  have hsum_cl := add_mem_closedForwardCone4D hp hy
  have hsq : (properTime4D p + properTime4D y) ^ 2 ≤ (properTime4D (p + y)) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hadd 2
  unfold properTime4D at hsq ⊢
  rw [Real.sq_sqrt hsum_cl.2, add_sq, Real.sq_sqrt hp.2, Real.sq_sqrt hy.2] at hsq
  have hexp : minkowskiSq4 (p + y) = minkowskiSq4 p + minkowskiSq4 y + 2 * minkowskiInner4 p y := by
    unfold minkowskiSq4 minkowskiInner4
    dsimp
    ring
  linarith

/-- Strict linear energy damping in `ForwardCone4D`: if `y ∈ ForwardCone4D` with spatial norm
    `s = √(y_1^2 + y_2^2 + y_3^2) < y_0`, then for every `p ∈ ClosedForwardCone4D`,
    `(y_0 - s) * p_0 ≤ minkowskiInner4 p y`. -/
theorem minkowskiInner4_ge_cone_gap {p y : Spacetime4}
    (hp : p ∈ ClosedForwardCone4D) (hy : y ∈ ForwardCone4D) :
    (y 0 - Real.sqrt ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2)) * p 0 ≤ minkowskiInner4 p y := by
  let sp : ℝ := Real.sqrt ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2)
  let sy : ℝ := Real.sqrt ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2)
  have hsp_le : sp ≤ p 0 := by
    rw [← Real.sqrt_sq hp.1]
    refine Real.sqrt_le_sqrt ?_
    have h := hp.2
    unfold minkowskiSq4 at h
    linarith
  have hdot_sq : (p 1 * y 1 + p 2 * y 2 + p 3 * y 3) ^ 2 ≤ (sp * sy) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (p 1 * y 2 - p 2 * y 1),
      sq_nonneg (p 2 * y 3 - p 3 * y 2),
      sq_nonneg (p 3 * y 1 - p 1 * y 3)]
  have hprod_nonneg : 0 ≤ sp * sy := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hdot_le : p 1 * y 1 + p 2 * y 2 + p 3 * y 3 ≤ sp * sy := by
    nlinarith [sq_nonneg ((p 1 * y 1 + p 2 * y 2 + p 3 * y 3) + sp * sy)]
  have hsle : sp * sy ≤ p 0 * sy := mul_le_mul_of_nonneg_right hsp_le (Real.sqrt_nonneg _)
  unfold minkowskiInner4
  dsimp [sy] at hsle hdot_le ⊢
  linarith

/-- One-dimensional analytic identity helper on open convex subsets of `ℂ`. -/
lemma eqOn_zero_of_differentiableOn_convex {U : Set ℂ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {seq : ℕ → ℂ} (hseq_tend : Tendsto seq atTop (𝓝 z₀))
    (hseq_ne : ∀ k, seq k ≠ z₀)
    (hseq_zero : ∀ k, f (seq k) = 0) :
    ∀ z ∈ U, f z = 0 := by
  intro z hz
  have hnhds : Tendsto seq atTop (𝓝[≠] z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Filter.Eventually.of_forall hseq_ne⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, f w = 0 :=
    hnhds.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall hseq_zero))
  exact (hf.analyticOnNhd hU_open).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hU_conv.isPreconnected hz₀ hfreq hz

/-- Pure Wick-rotated difference vector `(i τ, y_1, y_2, y_3)` with `0 < τ`. -/
def wickVec4 (τ : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℂ :=
  fun μ ↦ if μ = 0 then Complex.I * (τ : ℂ) else (y μ : ℂ)

lemma imVec4_wickVec4 {τ : ℝ} (hτ : 0 < τ) (y : Fin 4 → ℝ) :
    imVec4 (wickVec4 τ y) ∈ ForwardCone4D := by
  have heq : imVec4 (wickVec4 τ y) = ![τ, 0, 0, 0] := by
    ext μ
    fin_cases μ <;> simp [imVec4, wickVec4]
  rw [heq]
  refine ⟨hτ, ?_⟩
  simp [minkowskiSq4]
  positivity

/-- Single-slot 4-coordinate analytic continuation from Wick vectors `(i τ, y_1, y_2, y_3)` to all
    `ζ` with `imVec4 ζ ∈ ForwardCone4D`. -/
lemma eq_zero_oneSlot_of_wickVec4_zero
    {g : (Fin 4 → ℂ) → ℂ}
    (hg_holo : ∀ (μ₀ : Fin 4) (w : Fin 4 → ℂ),
      imVec4 w ∈ ForwardCone4D →
      DifferentiableAt ℂ (fun z : ℂ ↦ g (Function.update w μ₀ z)) (w μ₀))
    (hg_wick : ∀ (τ : ℝ) (y : Fin 4 → ℝ), 0 < τ → g (wickVec4 τ y) = 0) :
    ∀ w : Fin 4 → ℂ, imVec4 w ∈ ForwardCone4D → g w = 0 := by
  -- Step 0: promote `w 0` from `i τ` (`τ > 0`) to arbitrary `z` with `0 < z.im` (keeping `Im w_1 = Im w_2 = Im w_3 = 0`).
  have hstep0 : ∀ (z₀ : ℂ) (x₁ x₂ x₃ : ℝ), 0 < z₀.im →
      g ![z₀, (x₁ : ℂ), (x₂ : ℂ), (x₃ : ℂ)] = 0 := by
    intro z₀ x₁ x₂ x₃ hz₀
    let base : Fin 4 → ℂ := ![Complex.I, (x₁ : ℂ), (x₂ : ℂ), (x₃ : ℂ)]
    let U₀ : Set ℂ := {z : ℂ | 0 < z.im}
    have hU₀_open : IsOpen U₀ := isOpen_lt continuous_const Complex.continuous_im
    have hU₀_conv : Convex ℝ U₀ := convex_halfSpace_im_gt 0
    have hmem : ∀ z ∈ U₀, imVec4 (Function.update base 0 z) ∈ ForwardCone4D := by
      intro z hz
      have hz' : 0 < z.im := hz
      have him : imVec4 (Function.update base 0 z) = ![z.im, 0, 0, 0] := by
        ext μ; fin_cases μ <;> simp [imVec4, base]
      rw [him]
      exact ⟨hz', by simp [minkowskiSq4]; exact sq_pos_of_pos hz'⟩
    have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ g (Function.update base 0 z)) U₀ := by
      intro z hz
      have hd := hg_holo 0 (Function.update base 0 z) (hmem z hz)
      simp only [Function.update_idem, Function.update_self] at hd
      exact hd.differentiableWithinAt
    let seq : ℕ → ℂ := fun k ↦ Complex.I * ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝 Complex.I) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
      have h3 := h2.const_mul Complex.I
      simpa [seq] using h3
    have hseq_ne : ∀ k : ℕ, seq k ≠ Complex.I := by
      intro k hcon
      have him := congrArg Complex.im hcon
      simp only [seq, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at him
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hseq_zero : ∀ k : ℕ, g (Function.update base 0 (seq k)) = 0 := by
      intro k
      have heq : Function.update base 0 (seq k) =
          wickVec4 (1 + 1 / ((k : ℝ) + 1)) ![0, x₁, x₂, x₃] := by
        ext μ; fin_cases μ <;> simp [base, seq, wickVec4]
      rw [heq]
      exact hg_wick _ _ (by positivity)
    have hval := eqOn_zero_of_differentiableOn_convex hU₀_open hU₀_conv hf_diff
      (by simp [U₀] : Complex.I ∈ U₀) hseq_tend hseq_ne hseq_zero z₀ hz₀
    have hupd : Function.update base 0 z₀ = ![z₀, (x₁ : ℂ), (x₂ : ℂ), (x₃ : ℂ)] := by
      ext μ; fin_cases μ <;> simp [base]
    rwa [hupd] at hval
  -- Helper for open horizontal strip `{z : ℂ | |z.im| < r}` (`0 < r`).
  have hstrip_open : ∀ r : ℝ, IsOpen {z : ℂ | |z.im| < r} := fun r ↦
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hstrip_conv : ∀ r : ℝ, Convex ℝ {z : ℂ | |z.im| < r} := by
    intro r u hu v hv a b ha hb hab
    change |u.im| < r at hu
    change |v.im| < r at hv
    show |(a • u + b • v).im| < r
    calc |(a • u + b • v).im|
        = |a * u.im + b * v.im| := by simp
      _ ≤ |a * u.im| + |b * v.im| := abs_add_le _ _
      _ = a * |u.im| + b * |v.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * r + b * r := by
          rcases ha.eq_or_lt with rfl | ha_pos
          · simp only [zero_add] at hab; subst hab; linarith
          · nlinarith
      _ = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]
  let realSeq : ℕ → ℂ := fun k ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hreal_tend : Tendsto realSeq atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hreal_ne : ∀ k : ℕ, realSeq k ≠ 0 := by
    intro k
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  -- Step 1: promote `w 1` to arbitrary `z₁` with `|z₁.im| < z₀.im`.
  have hstep1 : ∀ (z₀ z₁ : ℂ) (x₂ x₃ : ℝ), 0 < z₀.im → |z₁.im| < z₀.im →
      g ![z₀, z₁, (x₂ : ℂ), (x₃ : ℂ)] = 0 := by
    intro z₀ z₁ x₂ x₃ hz₀ hz₁
    let base : Fin 4 → ℂ := ![z₀, 0, (x₂ : ℂ), (x₃ : ℂ)]
    let U₁ : Set ℂ := {z : ℂ | |z.im| < z₀.im}
    have hmem : ∀ z ∈ U₁, imVec4 (Function.update base 1 z) ∈ ForwardCone4D := by
      intro z hz
      have him : imVec4 (Function.update base 1 z) = ![z₀.im, z.im, 0, 0] := by
        ext μ; fin_cases μ <;> simp [imVec4, base]
      rw [him]
      refine ⟨hz₀, ?_⟩
      have hsq : z.im ^ 2 < z₀.im ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hz₀])
      simp only [minkowskiSq4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      linarith
    have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ g (Function.update base 1 z)) U₁ := by
      intro z hz
      have hd := hg_holo 1 (Function.update base 1 z) (hmem z hz)
      simp only [Function.update_idem, Function.update_self] at hd
      exact hd.differentiableWithinAt
    have hseq_zero : ∀ k : ℕ, g (Function.update base 1 (realSeq k)) = 0 := by
      intro k
      have hupd : Function.update base 1 (realSeq k) =
          ![z₀, ((1 / ((k : ℝ) + 1) : ℝ) : ℂ), (x₂ : ℂ), (x₃ : ℂ)] := by
        ext μ; fin_cases μ <;> simp [base, realSeq]
      rw [hupd]
      exact hstep0 z₀ _ x₂ x₃ hz₀
    have hval := eqOn_zero_of_differentiableOn_convex (hstrip_open z₀.im) (hstrip_conv z₀.im)
      hf_diff (by simp [U₁, hz₀] : (0 : ℂ) ∈ U₁) hreal_tend hreal_ne hseq_zero z₁ hz₁
    have hupd : Function.update base 1 z₁ = ![z₀, z₁, (x₂ : ℂ), (x₃ : ℂ)] := by
      ext μ; fin_cases μ <;> simp [base]
    rwa [hupd] at hval
  -- Step 2: promote `w 2` to arbitrary `z₂` with `z₁.im^2 + z₂.im^2 < z₀.im^2`.
  have hstep2 : ∀ (z₀ z₁ z₂ : ℂ) (x₃ : ℝ), 0 < z₀.im → z₁.im ^ 2 + z₂.im ^ 2 < z₀.im ^ 2 →
      g ![z₀, z₁, z₂, (x₃ : ℂ)] = 0 := by
    intro z₀ z₁ z₂ x₃ hz₀ hz₁₂
    have hr₂_pos : 0 < Real.sqrt (z₀.im ^ 2 - z₁.im ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z₂.im])
    let r₂ := Real.sqrt (z₀.im ^ 2 - z₁.im ^ 2)
    have hr₂_sq : r₂ ^ 2 = z₀.im ^ 2 - z₁.im ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg z₂.im])
    have hz₁_lt : |z₁.im| < z₀.im := by
      have h1 : z₁.im ^ 2 < z₀.im ^ 2 := by nlinarith [sq_nonneg z₂.im]
      have h2 := sq_lt_sq.mp h1
      rwa [abs_of_pos hz₀] at h2
    let base : Fin 4 → ℂ := ![z₀, z₁, 0, (x₃ : ℂ)]
    let U₂ : Set ℂ := {z : ℂ | |z.im| < r₂}
    have hmem : ∀ z ∈ U₂, imVec4 (Function.update base 2 z) ∈ ForwardCone4D := by
      intro z hz
      have him : imVec4 (Function.update base 2 z) = ![z₀.im, z₁.im, z.im, 0] := by
        ext μ; fin_cases μ <;> simp [imVec4, base]
      rw [him]
      refine ⟨hz₀, ?_⟩
      have hsq : z.im ^ 2 < r₂ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr₂_pos])
      simp only [minkowskiSq4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      linarith [hr₂_sq, hsq]
    have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ g (Function.update base 2 z)) U₂ := by
      intro z hz
      have hd := hg_holo 2 (Function.update base 2 z) (hmem z hz)
      simp only [Function.update_idem, Function.update_self] at hd
      exact hd.differentiableWithinAt
    have hseq_zero : ∀ k : ℕ, g (Function.update base 2 (realSeq k)) = 0 := by
      intro k
      have hupd : Function.update base 2 (realSeq k) =
          ![z₀, z₁, ((1 / ((k : ℝ) + 1) : ℝ) : ℂ), (x₃ : ℂ)] := by
        ext μ; fin_cases μ <;> simp [base, realSeq]
      rw [hupd]
      exact hstep1 z₀ z₁ _ x₃ hz₀ hz₁_lt
    have hz₂_in : z₂ ∈ U₂ := by
      show |z₂.im| < r₂
      have h1 : z₂.im ^ 2 < r₂ ^ 2 := by linarith [hr₂_sq, hz₁₂]
      have h2 := sq_lt_sq.mp h1
      rwa [abs_of_pos hr₂_pos] at h2
    have hval := eqOn_zero_of_differentiableOn_convex (hstrip_open r₂) (hstrip_conv r₂)
      hf_diff (show (0 : ℂ) ∈ U₂ by dsimp [U₂, r₂]; simpa using hr₂_pos) hreal_tend hreal_ne
      hseq_zero z₂ hz₂_in
    have hupd : Function.update base 2 z₂ = ![z₀, z₁, z₂, (x₃ : ℂ)] := by
      ext μ; fin_cases μ <;> simp [base]
    rwa [hupd] at hval
  -- Step 3: promote `w 3` to arbitrary `z₃` with `imVec4 w ∈ ForwardCone4D`.
  intro w hw
  rcases hw with ⟨hw0, hwsq⟩
  unfold imVec4 at hw0
  unfold minkowskiSq4 imVec4 at hwsq
  have hr₃_pos : 0 < Real.sqrt ((w 0).im ^ 2 - (w 1).im ^ 2 - (w 2).im ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (w 3).im])
  let r₃ := Real.sqrt ((w 0).im ^ 2 - (w 1).im ^ 2 - (w 2).im ^ 2)
  have hr₃_sq : r₃ ^ 2 = (w 0).im ^ 2 - (w 1).im ^ 2 - (w 2).im ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (w 3).im])
  have hw12 : (w 1).im ^ 2 + (w 2).im ^ 2 < (w 0).im ^ 2 := by nlinarith [sq_nonneg (w 3).im]
  let base : Fin 4 → ℂ := ![w 0, w 1, w 2, 0]
  let U₃ : Set ℂ := {z : ℂ | |z.im| < r₃}
  have hmem : ∀ z ∈ U₃, imVec4 (Function.update base 3 z) ∈ ForwardCone4D := by
    intro z hz
    have him : imVec4 (Function.update base 3 z) = ![(w 0).im, (w 1).im, (w 2).im, z.im] := by
      ext μ; fin_cases μ <;> simp [imVec4, base]
    rw [him]
    refine ⟨hw0, ?_⟩
    have hsq : z.im ^ 2 < r₃ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr₃_pos])
    simp only [minkowskiSq4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    linarith [hr₃_sq, hsq]
  have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ g (Function.update base 3 z)) U₃ := by
    intro z hz
    have hd := hg_holo 3 (Function.update base 3 z) (hmem z hz)
    simp only [Function.update_idem, Function.update_self] at hd
    exact hd.differentiableWithinAt
  have hseq_zero : ∀ k : ℕ, g (Function.update base 3 (realSeq k)) = 0 := by
    intro k
    have hupd : Function.update base 3 (realSeq k) =
        ![w 0, w 1, w 2, ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)] := by
      ext μ; fin_cases μ <;> simp [base, realSeq]
    rw [hupd]
    exact hstep2 (w 0) (w 1) (w 2) _ hw0 hw12
  have hw3_in : w 3 ∈ U₃ := by
    show |(w 3).im| < r₃
    have h1 : (w 3).im ^ 2 < r₃ ^ 2 := by linarith [hr₃_sq, hwsq]
    have h2 := sq_lt_sq.mp h1
    rwa [abs_of_pos hr₃_pos] at h2
  have hval := eqOn_zero_of_differentiableOn_convex (hstrip_open r₃) (hstrip_conv r₃)
    hf_diff (show (0 : ℂ) ∈ U₃ by dsimp [U₃, r₃]; simpa using hr₃_pos) hreal_tend hreal_ne
    hseq_zero (w 3) hw3_in
  have hupd : Function.update base 3 (w 3) = w := by
    ext μ; fin_cases μ <;> simp [base]
  rwa [hupd] at hval

/-- **COORDINATEWISE 1-VARIABLE WICK UNIQUENESS ON `ForwardTubeSet m` (`P3`):**
    Any function `H : (Fin m → Fin 4 → ℂ) → ℂ` satisfying `hTube_holo` (single-variable complex
    differentiability in each `(j₀, μ₀)` on `ForwardTubeSet m`) that vanishes on all positive-time
    Euclidean Wick difference configurations `(i τ_j, y_{j,1}, y_{j,2}, y_{j,3})` (`0 < τ_j`)
    vanishes identically on all of `ForwardTubeSet m`. -/
theorem eq_zero_on_forwardTubeSet_of_wick_zero :
    ∀ {m : ℕ} {H : (Fin m → Fin 4 → ℂ) → ℂ},
      (∀ (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ),
        ζ₀ ∈ ForwardTubeSet m →
        DifferentiableAt ℂ
          (fun z : ℂ ↦ H (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z))) (ζ₀ j₀ μ₀)) →
      (∀ (τ : Fin m → ℝ) (y : Fin m → Fin 4 → ℝ),
        (∀ j : Fin m, 0 < τ j) → H (fun j ↦ wickVec4 (τ j) (y j)) = 0) →
      ∀ ζ ∈ ForwardTubeSet m, H ζ = 0
  | 0, H, _, hwick, ζ, _ => by
    have heq : ζ = (fun j : Fin 0 ↦ wickVec4 1 (fun _ ↦ 0)) := funext fun j ↦ j.elim0
    rw [heq]
    exact hwick (fun _ ↦ 1) (fun _ _ ↦ 0) (fun j ↦ j.elim0)
  | m + 1, H, hholo, hwick, ζ, hζ => by
    -- First freeze slot `0` at `ζ 0` by applying `eq_zero_oneSlot_of_wickVec4_zero` when tail is Wick,
    -- then apply induction hypothesis on the `m`-slot tail!
    have hslot0 : ∀ (τ_tail : Fin m → ℝ) (y_tail : Fin m → Fin 4 → ℝ),
        (∀ j : Fin m, 0 < τ_tail j) →
        H (Fin.cons (ζ 0) (fun j ↦ wickVec4 (τ_tail j) (y_tail j))) = 0 := by
      intro τ_tail y_tail hτ_tail
      let g : (Fin 4 → ℂ) → ℂ := fun w ↦
        H (Fin.cons w (fun j ↦ wickVec4 (τ_tail j) (y_tail j)))
      refine eq_zero_oneSlot_of_wickVec4_zero (g := g) ?_ ?_ (ζ 0) (hζ 0)
      · intro μ₀ w hw
        let ζ_base : Fin (m + 1) → Fin 4 → ℂ :=
          Fin.cons w (fun j ↦ wickVec4 (τ_tail j) (y_tail j))
        have hbase_mem : ζ_base ∈ ForwardTubeSet (m + 1) := by
          intro k
          cases k using Fin.cases with
          | zero => exact hw
          | succ j => exact imVec4_wickVec4 (hτ_tail j) (y_tail j)
        have hd := hholo 0 μ₀ ζ_base hbase_mem
        have hfun : (fun z : ℂ ↦ g (Function.update w μ₀ z)) =
            (fun z : ℂ ↦ H (Function.update ζ_base 0 (Function.update (ζ_base 0) μ₀ z))) := by
          funext z
          dsimp [g, ζ_base]
          congr 1
          ext k
          cases k using Fin.cases <;> simp
        rw [hfun]
        exact hd
      · intro τ₀ y₀ hτ₀
        dsimp [g]
        have heq : Fin.cons (wickVec4 τ₀ y₀) (fun j ↦ wickVec4 (τ_tail j) (y_tail j)) =
            (fun k ↦ wickVec4 (@Fin.cons m (fun _ ↦ ℝ) τ₀ τ_tail k)
              (@Fin.cons m (fun _ ↦ Fin 4 → ℝ) y₀ y_tail k)) := by
          ext k μ
          cases k using Fin.cases <;> simp
        rw [heq]
        exact hwick _ _ (fun k ↦ Fin.cases hτ₀ hτ_tail k)
    let H_tail : (Fin m → Fin 4 → ℂ) → ℂ := fun η ↦ H (Fin.cons (ζ 0) η)
    have htail_holo : ∀ (j₀ : Fin m) (μ₀ : Fin 4) (η₀ : Fin m → Fin 4 → ℂ),
        η₀ ∈ ForwardTubeSet m →
        DifferentiableAt ℂ
          (fun z : ℂ ↦ H_tail (Function.update η₀ j₀ (Function.update (η₀ j₀) μ₀ z)))
          (η₀ j₀ μ₀) := by
      intro j₀ μ₀ η₀ hη₀
      let ζ_base : Fin (m + 1) → Fin 4 → ℂ := Fin.cons (ζ 0) η₀
      have hbase_mem : ζ_base ∈ ForwardTubeSet (m + 1) := by
        intro k
        cases k using Fin.cases with
        | zero => exact hζ 0
        | succ j => exact hη₀ j
      have hd := hholo j₀.succ μ₀ ζ_base hbase_mem
      have hfun : (fun z : ℂ ↦ H_tail (Function.update η₀ j₀ (Function.update (η₀ j₀) μ₀ z))) =
          (fun z : ℂ ↦ H (Function.update ζ_base j₀.succ (Function.update (ζ_base j₀.succ) μ₀ z))) := by
        funext z
        dsimp [H_tail, ζ_base]
        congr 1
        ext k
        cases k using Fin.cases with
        | zero =>
          rw [Function.update_of_ne (Fin.succ_ne_zero j₀).symm]
          simp
        | succ j =>
          by_cases hj : j = j₀
          · subst hj; simp
          · have hne : j.succ ≠ j₀.succ := fun h ↦ hj (Fin.succ_inj.mp h)
            simp [hj, hne]
      rw [hfun]
      exact hd
    have hval := eq_zero_on_forwardTubeSet_of_wick_zero htail_holo hslot0
      (fun j ↦ ζ j.succ) (fun j ↦ hζ j.succ)
    dsimp [H_tail] at hval
    have hcons : Fin.cons (ζ 0) (fun j ↦ ζ j.succ) = ζ := by
      ext k μ
      cases k using Fin.cases <;> simp
    rwa [hcons] at hval

/-- Diagonal real Lorentz action on `m` complex 4-vectors `(Fin m → Fin 4 → ℂ)`. -/
def lorentzTubeAct (m : ℕ) (Λ : ProperOrthochronousLorentz4)
    (ζ : Fin m → Fin 4 → ℂ) : Fin m → Fin 4 → ℂ :=
  fun j μ ↦ ∑ ν : Fin 4, (Λ.mat μ ν : ℂ) * ζ j ν

lemma imVec4_lorentzTubeAct (m : ℕ) (Λ : ProperOrthochronousLorentz4)
    (ζ : Fin m → Fin 4 → ℂ) (j : Fin m) :
    imVec4 (lorentzTubeAct m Λ ζ j) = Matrix.mulVec Λ.mat (imVec4 (ζ j)) := by
  ext μ
  simp [imVec4, lorentzTubeAct, Matrix.mulVec, dotProduct]

lemma lorentzTubeAct_mem_forwardTubeSet (m : ℕ) (Λ : ProperOrthochronousLorentz4)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    lorentzTubeAct m Λ ζ ∈ ForwardTubeSet m := by
  intro j
  rw [imVec4_lorentzTubeAct]
  exact mem_forwardCone4D_mulVec Λ (hζ j)

lemma lorentzTubeAct_mul (m : ℕ) (Λ₁ Λ₂ : ProperOrthochronousLorentz4)
    (ζ : Fin m → Fin 4 → ℂ) :
    lorentzTubeAct m (Λ₁ * Λ₂) ζ = lorentzTubeAct m Λ₁ (lorentzTubeAct m Λ₂ ζ) := by
  ext j μ
  change ∑ ν : Fin 4, ((Λ₁.mat * Λ₂.mat) μ ν : ℂ) * ζ j ν =
    ∑ k : Fin 4, (Λ₁.mat μ k : ℂ) * ∑ ν : Fin 4, (Λ₂.mat k ν : ℂ) * ζ j ν
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Spatial `SO(3)` Euclidean rotation of `x : SpacetimeN (m + 1)` commutes with `wickDiff m`. -/
lemma wickDiff_o4EquivN_blockSO3 (m : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : SpacetimeN (m + 1)) :
    wickDiff m (o4EquivN (m + 1) (blockSO3Orthogonal R) x) =
      lorentzTubeAct m (blockSO3Lorentz R) (wickDiff m x) := by
  ext j μ
  cases μ using Fin.cases with
  | zero =>
    change Complex.I *
        (((Matrix.mulVec (blockSO3Mat R.1) (x j.succ)) 0 -
          (Matrix.mulVec (blockSO3Mat R.1) (x j.castSucc)) 0 : ℝ) : ℂ) =
      ∑ ν : Fin 4, (blockSO3Mat R.1 0 ν : ℂ) * wickDiff m x j ν
    rw [blockSO3Mat_mulVec_zero, blockSO3Mat_mulVec_zero, Fin.sum_univ_succ]
    simp [wickDiff]
  | succ i =>
    simp only [wickDiff, Fin.succ_ne_zero, ↓reduceIte, lorentzTubeAct, blockSO3Lorentz,
      Fin.sum_univ_succ, blockSO3Mat_succ_zero, Complex.ofReal_zero, zero_mul, zero_add,
      blockSO3Mat_succ_succ, o4EquivN, o4Equiv4, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk]
    change (((Matrix.mulVec (blockSO3Mat R.1) (x j.succ)) i.succ -
        (Matrix.mulVec (blockSO3Mat R.1) (x j.castSucc)) i.succ : ℝ) : ℂ) =
      ∑ k : Fin 3, (R.1 i k : ℂ) * ((x j.succ k.succ - x j.castSucc k.succ : ℝ) : ℂ)
    rw [blockSO3Mat_mulVec_succ, blockSO3Mat_mulVec_succ]
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]

/-- Complexified `(0, 1)` Lorentz boost `B_{01}(z)` (`z ∈ ℂ`) acting on `m` complex 4-vectors. -/
def complexBoost01Act (m : ℕ) (z : ℂ) (ζ : Fin m → Fin 4 → ℂ) : Fin m → Fin 4 → ℂ :=
  fun j μ ↦
    if μ = 0 then Complex.cosh z * ζ j 0 + Complex.sinh z * ζ j 1
    else if μ = 1 then Complex.sinh z * ζ j 0 + Complex.cosh z * ζ j 1
    else ζ j μ

lemma complexBoost01Act_ofReal (m : ℕ) (χ : ℝ) (ζ : Fin m → Fin 4 → ℂ) :
    complexBoost01Act m (χ : ℂ) ζ = lorentzTubeAct m (boost01 χ) ζ := by
  ext j μ
  fin_cases μ <;>
    simp [complexBoost01Act, lorentzTubeAct, boost01, boost01Mat, Fin.sum_univ_four,
      Complex.ofReal_cosh, Complex.ofReal_sinh]

lemma o4EquivN_rot01Angle_apply (n : ℕ) (θ : ℝ) (x : SpacetimeN n) (k : Fin n) :
    o4EquivN n (rot01Angle θ) x k =
      ![Real.cos θ * x k 0 - Real.sin θ * x k 1,
        Real.sin θ * x k 0 + Real.cos θ * x k 1,
        x k 2, x k 3] := by
  change Matrix.mulVec (rot01Matrix (Real.cos θ) (Real.sin θ)) (x k) = _
  exact rot01Matrix_mulVec (Real.cos θ) (Real.sin θ) (x k)

/-- At `z = -I * θ`, `complexBoost01Act` on `wickDiff m x` equals `wickDiff m` of the Euclidean
    `rot01Angle θ` rotation! -/
theorem complexBoost01Act_neg_mul_I_wickDiff (m : ℕ) (θ : ℝ) (x : SpacetimeN (m + 1)) :
    complexBoost01Act m (-Complex.I * (θ : ℂ)) (wickDiff m x) =
      wickDiff m (o4EquivN (m + 1) (rot01Angle θ) x) := by
  have hcosh : Complex.cosh (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) := by
    rw [neg_mul, Complex.cosh_neg, mul_comm, Complex.cosh_mul_I, Complex.ofReal_cos]
  have hsinh : Complex.sinh (-Complex.I * (θ : ℂ)) = -Complex.I * (Real.sin θ : ℂ) := by
    rw [neg_mul, Complex.sinh_neg, mul_comm Complex.I, Complex.sinh_mul_I, Complex.ofReal_sin]
    ring
  ext j μ
  unfold complexBoost01Act wickDiff
  rw [o4EquivN_rot01Angle_apply, o4EquivN_rot01Angle_apply]
  fin_cases μ
  · simp only [Fin.zero_eta, Fin.isValue, (by decide : (1 : Fin 4) ≠ 0), ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hcosh, hsinh,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add]
    ring
  · simp only [Fin.mk_one, Fin.isValue, (by decide : (1 : Fin 4) ≠ 0), (by decide : (0 : Fin 4) = 0),
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      hcosh, hsinh, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((x j.succ 0 : ℂ) - (x j.castSucc 0 : ℂ)) * (Real.sin θ : ℂ) * hI2
  · simp
  · simp

/-- Uniform strip preservation: for any Wick vector `wickVec4 τ y` and `z ∈ ℂ` with
    `0 < τ * Real.cos z.im + y 1 * Real.sin z.im`, `complexBoost01Act` keeps `imVec4` inside
    `ForwardCone4D` for EVERY `z.re ∈ ℝ` simultaneously! -/
lemma imVec4_complexBoost01Act_wickVec4 {z : ℂ} {τ : ℝ} {y : Fin 4 → ℝ}
    (hstrip : 0 < τ * Real.cos z.im + y 1 * Real.sin z.im) :
    imVec4 (complexBoost01Act 1 z (fun _ ↦ wickVec4 τ y) 0) ∈ ForwardCone4D := by
  let u : ℝ := z.re
  let v : ℝ := z.im
  let α : ℝ := τ * Real.cos v + y 1 * Real.sin v
  have hz_eq : z = (u : ℂ) + (v : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hcosh_im : (Complex.cosh z * (Complex.I * (τ : ℂ)) + Complex.sinh z * (y 1 : ℂ)).im =
      α * Real.cosh u := by
    rw [hz_eq, Complex.cosh_add, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re,
      Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, α]
    ring
  have hsinh_im : (Complex.sinh z * (Complex.I * (τ : ℂ)) + Complex.cosh z * (y 1 : ℂ)).im =
      α * Real.sinh u := by
    rw [hz_eq, Complex.cosh_add, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re,
      Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, α]
    ring
  have him : imVec4 (complexBoost01Act 1 z (fun _ ↦ wickVec4 τ y) 0) =
      ![α * Real.cosh u, α * Real.sinh u, 0, 0] := by
    ext μ
    fin_cases μ
    · simpa [imVec4, complexBoost01Act, wickVec4] using hcosh_im
    · simpa [imVec4, complexBoost01Act, wickVec4] using hsinh_im
    · simp [imVec4, complexBoost01Act, wickVec4]
    · simp [imVec4, complexBoost01Act, wickVec4]
  rw [him]
  refine ⟨mul_pos hstrip (Real.cosh_pos u), ?_⟩
  simp only [minkowskiSq4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  have hcs := Real.cosh_sq_sub_sinh_sq u
  have hsq : (α * Real.cosh u) ^ 2 - (α * Real.sinh u) ^ 2 - 0 ^ 2 - 0 ^ 2 = α ^ 2 := by
    nlinarith [hcs]
  rw [hsq]
  exact sq_pos_of_pos hstrip

lemma differentiable_complexBoost01Act (m : ℕ) (ζ : Fin m → Fin 4 → ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ complexBoost01Act m z ζ) := by
  refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
  fin_cases μ
  · simp only [complexBoost01Act, Fin.isValue, ↓reduceIte]
    exact (Complex.differentiable_cosh.mul (differentiable_const _)).add
      (Complex.differentiable_sinh.mul (differentiable_const _))
  · simp only [complexBoost01Act, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte]
    exact (Complex.differentiable_sinh.mul (differentiable_const _)).add
      (Complex.differentiable_cosh.mul (differentiable_const _))
  · simp only [complexBoost01Act, Fin.isValue, (by decide : (2 : Fin 4) ≠ 0),
      (by decide : (2 : Fin 4) ≠ 1), ↓reduceIte]
    exact differentiable_const _
  · simp only [complexBoost01Act, Fin.isValue, (by decide : (3 : Fin 4) ≠ 0),
      (by decide : (3 : Fin 4) ≠ 1), ↓reduceIte]
    exact differentiable_const _

/-- Realise any positive-time difference family `(τ, y)` as `wickDiff m x` of an explicit
    cumulative sum configuration `x : SpacetimeN (m + 1)`. -/
def cumSpacetime (m : ℕ) (τ : Fin m → ℝ) (y : Fin m → Fin 4 → ℝ) : SpacetimeN (m + 1) :=
  fun k μ ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k.1),
    (if μ = 0 then τ i else y i μ)

lemma cumSpacetime_diff (m : ℕ) (τ : Fin m → ℝ) (y : Fin m → Fin 4 → ℝ)
    (j : Fin m) (μ : Fin 4) :
    cumSpacetime m τ y j.succ μ - cumSpacetime m τ y j.castSucc μ =
      (if μ = 0 then τ j else y j μ) := by
  unfold cumSpacetime
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < j.succ.1) =
      insert j (Finset.univ.filter (fun i : Fin m ↦ i.1 < j.castSucc.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hj_not_mem : j ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 < j.castSucc.1) := by
    simp
  rw [hfilt, Finset.sum_insert hj_not_mem, add_sub_cancel_right]

lemma wickDiff_cumSpacetime (m : ℕ) (τ : Fin m → ℝ) (y : Fin m → Fin 4 → ℝ) :
    wickDiff m (cumSpacetime m τ y) = fun j ↦ wickVec4 (τ j) (y j) := by
  ext j μ
  fin_cases μ <;> simp [wickDiff, wickVec4, cumSpacetime_diff]

/-- **EUCLIDEAN `O(4)` + FORWARD-TUBE HOLOMORPHY ⇒ FULL `SO⁺(1, 3)` LORENTZ INVARIANCE (`P4a`):**
    Any `T : (Fin m → Fin 4 → ℂ) → ℂ` with `DifferentiableOn ℂ T (ForwardTubeSet m)` whose
    positive-time Euclidean Wick restriction is locally `O(4)`-invariant satisfies
    `T (lorentzTubeAct m Λ ζ) = T ζ` for ALL `Λ : ProperOrthochronousLorentz4` and ALL
    `ζ ∈ ForwardTubeSet m`. -/
theorem tubeFn_lorentz_of_holo_and_wick_o4 {m : ℕ}
    {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_wick_o4 : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) R x) j.succ 0 - (o4EquivN (m + 1) R x) j.castSucc 0) →
      T (wickDiff m (o4EquivN (m + 1) R x)) = T (wickDiff m x)) :
    ∀ (Λ : ProperOrthochronousLorentz4) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m → T (lorentzTubeAct m Λ ζ) = T ζ := by
  -- Helper converting `DifferentiableOn` on open `ForwardTubeSet m` to coordinatewise `DifferentiableAt`.
  have hcoord_diff : ∀ {F : (Fin m → Fin 4 → ℂ) → ℂ},
      DifferentiableOn ℂ F (ForwardTubeSet m) →
      ∀ (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ),
        ζ₀ ∈ ForwardTubeSet m →
        DifferentiableAt ℂ
          (fun z : ℂ ↦ F (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z))) (ζ₀ j₀ μ₀) := by
    intro F hF j₀ μ₀ ζ₀ hζ₀
    have hF_at : DifferentiableAt ℂ F ζ₀ := hF.differentiableAt ((isOpen_forwardTubeSet m).mem_nhds hζ₀)
    have hupd_diff : DifferentiableAt ℂ
        (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)) (ζ₀ j₀ μ₀) := by
      refine differentiableAt_pi.mpr fun j ↦ differentiableAt_pi.mpr fun μ ↦ ?_
      by_cases hj : j = j₀
      · subst hj
        by_cases hμ : μ = μ₀
        · subst hμ
          simp
        · simp [hμ]
      · simp [hj]
    have hself : Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀)) = ζ₀ := by
      simp
    exact (hself ▸ hF_at).comp (ζ₀ j₀ μ₀) hupd_diff
  have hlorentz_diff : ∀ Λ : ProperOrthochronousLorentz4,
      DifferentiableOn ℂ (fun ζ ↦ T (lorentzTubeAct m Λ ζ) - T ζ) (ForwardTubeSet m) := by
    intro Λ
    have hlin_diff : Differentiable ℂ (lorentzTubeAct m Λ) := by
      unfold lorentzTubeAct
      fun_prop
    exact (hT_holo.comp hlin_diff.differentiableOn (fun ζ hζ ↦ lorentzTubeAct_mem_forwardTubeSet m Λ hζ)).sub
      hT_holo
  -- Step 1: Spatial `SO(3)` invariance on all of `ForwardTubeSet m`.
  have hSO3 : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m → T (lorentzTubeAct m (blockSO3Lorentz R) ζ) = T ζ := by
    intro R ζ hζ
    suffices h0 : (fun w ↦ T (lorentzTubeAct m (blockSO3Lorentz R) w) - T w) ζ = 0 from
      sub_eq_zero.mp h0
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (hcoord_diff (hlorentz_diff (blockSO3Lorentz R))) ?_ ζ hζ
    intro τ y hτ
    let x := cumSpacetime m τ y
    have hx_pos : ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 := by
      intro j
      have hd := cumSpacetime_diff m τ y j 0
      simp at hd
      dsimp [x]
      linarith [hτ j, hd]
    have hRx_pos : ∀ j : Fin m,
        0 < (o4EquivN (m + 1) (blockSO3Orthogonal R) x) j.succ 0 -
            (o4EquivN (m + 1) (blockSO3Orthogonal R) x) j.castSucc 0 := by
      intro j
      change 0 < Matrix.mulVec (blockSO3Mat R.1) (x j.succ) 0 -
        Matrix.mulVec (blockSO3Mat R.1) (x j.castSucc) 0
      rw [blockSO3Mat_mulVec_zero, blockSO3Mat_mulVec_zero]
      exact hx_pos j
    have heq := hT_wick_o4 (blockSO3Orthogonal R) x hx_pos hRx_pos
    rw [wickDiff_o4EquivN_blockSO3] at heq
    rw [← wickDiff_cumSpacetime m τ y]
    exact sub_eq_zero.mpr heq
  -- Step 2: `boost01 χ` invariance on all of `ForwardTubeSet m` via complexified boost strip.
  have hBoost : ∀ (χ : ℝ) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m → T (lorentzTubeAct m (boost01 χ) ζ) = T ζ := by
    intro χ ζ hζ
    suffices h0 : (fun w ↦ T (lorentzTubeAct m (boost01 χ) w) - T w) ζ = 0 from
      sub_eq_zero.mp h0
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (hcoord_diff (hlorentz_diff (boost01 χ))) ?_ ζ hζ
    intro τ y hτ
    let x := cumSpacetime m τ y
    let ζ_w := fun j : Fin m ↦ wickVec4 (τ j) (y j)
    have hζ_eq : wickDiff m x = ζ_w := wickDiff_cumSpacetime m τ y
    -- Choose small strip half-width `δ ∈ (0, π/3)` so `τ j * cos v + y j 1 * sin v > 0` for `|v| < δ`.
    let M₁ : ℝ := 1 + ∑ j : Fin m, |y j 1|
    have hM₁_pos : 0 < M₁ := by
      have hsum : 0 ≤ ∑ j : Fin m, |y j 1| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    -- Also take minimum of `{1} ∪ {τ j}` so it works uniformly including `m = 0`.
    let τ_min : ℝ := Finset.inf' (insert (1 : ℝ) (Finset.univ.image τ))
      (Finset.insert_nonempty 1 (Finset.univ.image τ)) id
    have hτ_min_pos : 0 < τ_min := by
      dsimp [τ_min]
      rw [Finset.lt_inf'_iff]
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact one_pos
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'
        exact hτ j
    have hτ_le : ∀ j : Fin m, τ_min ≤ τ j := fun j ↦
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ (Finset.mem_univ j)))
    let δ : ℝ := min 1 (τ_min / (4 * M₁))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hτ_min_pos (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_bound : δ * M₁ ≤ τ_min / 4 := by
      have hle : δ ≤ τ_min / (4 * M₁) := min_le_right _ _
      calc δ * M₁ ≤ (τ_min / (4 * M₁)) * M₁ := mul_le_mul_of_nonneg_right hle hM₁_pos.le
        _ = τ_min / 4 := by field_simp [hM₁_pos.ne']
    have hstrip_ineq : ∀ {v : ℝ}, |v| < δ → ∀ j : Fin m, 0 < τ j * Real.cos v + y j 1 * Real.sin v := by
      intro v hv j
      have hv_le1 : |v| ≤ 1 := hv.le.trans hδ_le1
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos v := by
        have h1 : 1 - v ^ 2 / 2 ≤ Real.cos v := Real.one_sub_sq_div_two_le_cos
        have hv2 : v ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by rwa [abs_one])
        linarith
      have hsin_le : |Real.sin v| ≤ δ := (Real.abs_sin_le_abs).trans hv.le
      have hy_le : |y j 1| ≤ M₁ := by
        have h1 : |y j 1| ≤ ∑ k : Fin m, |y k 1| :=
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (y k 1)) (Finset.mem_univ j)
        dsimp [M₁]
        linarith
      have hprod_abs : |y j 1 * Real.sin v| ≤ τ_min / 4 := by
        rw [abs_mul]
        calc |y j 1| * |Real.sin v| ≤ M₁ * δ :=
              mul_le_mul hy_le hsin_le (abs_nonneg _) hM₁_pos.le
          _ = δ * M₁ := mul_comm _ _
          _ ≤ τ_min / 4 := hδ_bound
      have hneg_le : -(τ_min / 4) ≤ y j 1 * Real.sin v := (abs_le.mp hprod_abs).1
      have hτj := hτ_le j
      have hτj_pos := hτ j
      nlinarith
    let S : Set ℂ := {z : ℂ | |z.im| < δ}
    have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hS_conv : Convex ℝ S := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change |z₁.im| < δ at hz₁
      change |z₂.im| < δ at hz₂
      show |(a • z₁ + b • z₂).im| < δ
      calc |(a • z₁ + b • z₂).im| = |a * z₁.im + b * z₂.im| := by simp
        _ ≤ a * |z₁.im| + b * |z₂.im| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * δ + b * δ := by
            rcases ha.eq_or_lt with rfl | ha_pos
            · simp only [zero_add] at hab; subst hab; linarith
            · nlinarith
        _ = (a + b) * δ := by ring
        _ = δ := by rw [hab, one_mul]
    have hmem_S : ∀ z ∈ S, complexBoost01Act m z ζ_w ∈ ForwardTubeSet m := by
      intro z hz j
      have h1 := imVec4_complexBoost01Act_wickVec4 (z := z) (τ := τ j) (y := y j)
        (hstrip_ineq hz j)
      have heq_j : complexBoost01Act m z ζ_w j =
          complexBoost01Act 1 z (fun _ ↦ wickVec4 (τ j) (y j)) 0 := by
        ext μ; fin_cases μ <;> rfl
      rwa [heq_j]
    let f_strip : ℂ → ℂ := fun z ↦ T (complexBoost01Act m z ζ_w) - T ζ_w
    have hf_strip : DifferentiableOn ℂ f_strip S :=
      (hT_holo.comp (differentiable_complexBoost01Act m ζ_w).differentiableOn hmem_S).sub
        (differentiableOn_const _)
    let θ_seq : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 2)
    let z_seq : ℕ → ℂ := fun k ↦ -Complex.I * (θ_seq k : ℂ)
    have hz_tend : Tendsto z_seq atTop (𝓝 (0 : ℂ)) := by
      have hθ : Tendsto θ_seq atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h2 := h1.const_mul δ
        rw [mul_zero] at h2
        refine h2.congr fun k ↦ ?_
        dsimp [θ_seq, Function.comp]
        push_cast
        ring
      have h3 := ((Complex.continuous_ofReal.tendsto 0).comp hθ).const_mul (-Complex.I)
      simpa [z_seq] using h3
    have hz_ne : ∀ k : ℕ, z_seq k ≠ 0 := by
      intro k h0
      have him := congrArg Complex.im h0
      simp only [z_seq, Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero,
        Complex.ofReal_im, mul_zero, Complex.neg_im, Complex.I_im, Complex.ofReal_re,
        zero_add, Complex.zero_im, neg_eq_zero, one_mul] at him
      have hpos : 0 < θ_seq k := by dsimp [θ_seq]; positivity
      linarith
    have hz_zero : ∀ k : ℕ, f_strip (z_seq k) = 0 := by
      intro k
      dsimp [f_strip, z_seq]
      rw [← hζ_eq, complexBoost01Act_neg_mul_I_wickDiff]
      apply sub_eq_zero.mpr
      refine hT_wick_o4 (rot01Angle (θ_seq k)) x ?_ ?_
      · intro j
        have hd := cumSpacetime_diff m τ y j 0
        simp at hd
        dsimp [x]
        linarith [hτ j, hd]
      · intro j
        have hθ_lt : |-θ_seq k| < δ := by
          rw [abs_neg, abs_of_pos (by dsimp [θ_seq]; positivity)]
          dsimp [θ_seq]
          exact div_lt_self hδ_pos (by linarith)
        have hpos_rot := hstrip_ineq hθ_lt j
        rw [Real.cos_neg, Real.sin_neg] at hpos_rot
        have hrot_diff : (o4EquivN (m + 1) (rot01Angle (θ_seq k)) x) j.succ 0 -
            (o4EquivN (m + 1) (rot01Angle (θ_seq k)) x) j.castSucc 0 =
            τ j * Real.cos (θ_seq k) - y j 1 * Real.sin (θ_seq k) := by
          rw [o4EquivN_rot01Angle_apply, o4EquivN_rot01Angle_apply]
          simp only [Fin.isValue, Matrix.cons_val_zero]
          have hd0 := cumSpacetime_diff m τ y j 0
          have hd1 := cumSpacetime_diff m τ y j 1
          simp only [↓reduceIte, (by decide : (1 : Fin 4) ≠ 0)] at hd0 hd1
          dsimp [x]
          linear_combination Real.cos (θ_seq k) * hd0 - Real.sin (θ_seq k) * hd1
        linarith
    have hχ_val := eqOn_zero_of_differentiableOn_convex hS_open hS_conv hf_strip
      (by simp [S, hδ_pos] : (0 : ℂ) ∈ S) hz_tend hz_ne hz_zero
      (χ : ℂ) (by simp [S, hδ_pos])
    dsimp [f_strip] at hχ_val
    rwa [complexBoost01Act_ofReal] at hχ_val
  -- Step 3: Combine `SO(3)` and `boost01` via Cartan `K A K` (`properOrthochronousLorentz4_eq_so3_boost01_so3`).
  intro Λ ζ hζ
  obtain ⟨R₁, R₂, χ, _, _, rfl⟩ := properOrthochronousLorentz4_eq_so3_boost01_so3 Λ
  rw [lorentzTubeAct_mul, lorentzTubeAct_mul]
  have h1 := hSO3 R₁ (lorentzTubeAct m (boost01 χ) (lorentzTubeAct m (blockSO3Lorentz R₂) ζ))
    (lorentzTubeAct_mem_forwardTubeSet m (boost01 χ)
      (lorentzTubeAct_mem_forwardTubeSet m (blockSO3Lorentz R₂) hζ))
  have h2 := hBoost χ (lorentzTubeAct m (blockSO3Lorentz R₂) ζ)
    (lorentzTubeAct_mem_forwardTubeSet m (blockSO3Lorentz R₂) hζ)
  have h3 := hSO3 R₂ ζ hζ
  rw [h1, h2, h3]

/-! ## Part 2B. Pointwise Euclidean `O(4)` Bridge Extraction (`P4b`) -/

lemma continuous_wickDiff (m : ℕ) : Continuous (wickDiff m) := by
  unfold wickDiff
  refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
  by_cases hμ : μ = 0 <;> simp only [hμ, ↓reduceIte] <;> fun_prop

lemma wickDiff_mem_forwardTubeSet {m : ℕ} {x : SpacetimeN (m + 1)}
    (hx : ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) :
    wickDiff m x ∈ ForwardTubeSet m := by
  intro j
  have heq : wickDiff m x j = wickVec4 (x j.succ 0 - x j.castSucc 0)
      (fun μ ↦ x j.succ μ - x j.castSucc μ) := by
    ext μ
    by_cases hμ : μ = 0 <;> simp [wickDiff, wickVec4, hμ]
  rw [heq]
  exact imVec4_wickVec4 (hx j) _

lemma o4EquivN_apply_star_cancel (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (x : SpacetimeN n) :
    o4EquivN n R (o4EquivN n (star R) x) = x := by
  have hmul : R.1 * (star R).1 = 1 := (Unitary.mem_iff.mp R.2).2
  ext k μ
  change Matrix.mulVec R.1 (Matrix.mulVec (star R).1 (x k)) μ = x k μ
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

lemma o4EquivN_star_apply_cancel (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (x : SpacetimeN n) :
    o4EquivN n (star R) (o4EquivN n R x) = x := by
  have hmul : (star R).1 * R.1 = 1 := (Unitary.mem_iff.mp R.2).1
  ext k μ
  change Matrix.mulVec (star R).1 (Matrix.mulVec R.1 (x k)) μ = x k μ
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

lemma step_mono_fin {m : ℕ} {f : Fin (m + 1) → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : ∀ j : Fin m, τ ≤ f j.succ - f j.castSucc) :
    ∀ {i k : Fin (m + 1)}, i.1 < k.1 → τ ≤ f k - f i := by
  intro i k hik
  have hi_lt : i.1 < m := by omega
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k.1 = i.1 + 1 + d := ⟨k.1 - (i.1 + 1), by omega⟩
  induction d generalizing k with
  | zero =>
    let j₀ : Fin m := ⟨i.1, hi_lt⟩
    have hk_eq : k = j₀.succ := by ext; dsimp [j₀]; omega
    have hi_eq : i = j₀.castSucc := by ext; dsimp [j₀]
    calc τ ≤ f j₀.succ - f j₀.castSucc := hstep j₀
      _ = f k - f i := by rw [← hk_eq, ← hi_eq]
  | succ d ih =>
    have hid_lt : i.1 + 1 + d < m := by omega
    let j₁ : Fin m := ⟨i.1 + 1 + d, hid_lt⟩
    let k' : Fin (m + 1) := j₁.castSucc
    have h1 : τ ≤ f k' - f i := ih (by dsimp [k', j₁]; omega) rfl
    have hk_eq : k = j₁.succ := by ext; dsimp [j₁]; omega
    have h2 : τ ≤ f k - f k' := by
      calc τ ≤ f j₁.succ - f j₁.castSucc := hstep j₁
        _ = f k - f k' := by rw [← hk_eq]
    linarith

/-- **EUCLIDEAN `O(4)` BRIDGE EXTRACTION (`wickDiff_o4_eq_of_schwinger_bridge`, `P4b`):**
    If `T` is continuous on `ForwardTubeSet m` and bridges an `O(4)`-invariant off-diagonal
    Schwinger functional `S` on positive-time-ordered test functions, then `T ∘ wickDiff m`
    takes equal values at `x₀` and `o4EquivN (m + 1) R x₀` whenever both configurations are
    strictly positive-time-ordered. -/
theorem wickDiff_o4_eq_of_schwinger_bridge {m : ℕ}
    {S : OffDiagSchwartzSubmodule (m + 1) →ₗ[ℂ] ℂ}
    {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_cont : ContinuousOn T (ForwardTubeSet m))
    (hS_o4 : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule (m + 1)),
      S (offDiagO4N (m + 1) R F) = S F)
    (hBridge : ∀ F : OffDiagSchwartzSubmodule (m + 1),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      S F = ∫ x : SpacetimeN (m + 1), F.1 x * T (wickDiff m x))
    (R : Matrix.orthogonalGroup (Fin 4) ℝ) (x₀ : SpacetimeN (m + 1))
    (hx₀ : ∀ j : Fin m, 0 < x₀ j.succ 0 - x₀ j.castSucc 0)
    (hRx₀ : ∀ j : Fin m,
      0 < (o4EquivN (m + 1) R x₀) j.succ 0 - (o4EquivN (m + 1) R x₀) j.castSucc 0) :
    T (wickDiff m (o4EquivN (m + 1) R x₀)) = T (wickDiff m x₀) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · congr 1
    exact Subsingleton.elim _ _
  · by_contra hne
    let D : SpacetimeN (m + 1) → ℂ :=
      fun x ↦ T (wickDiff m (o4EquivN (m + 1) R x)) - T (wickDiff m x)
    have hDx₀_pos : 0 < ‖D x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let ε : ℝ := ‖D x₀‖ / 2
    have hε_pos : 0 < ε := half_pos hDx₀_pos
    let V_pos : Set (SpacetimeN (m + 1)) :=
      {x | (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) ∧
           (∀ j : Fin m,
             0 < (o4EquivN (m + 1) R x) j.succ 0 - (o4EquivN (m + 1) R x) j.castSucc 0)}
    have hV_open : IsOpen V_pos := by
      have hV1 : IsOpen {x : SpacetimeN (m + 1) | ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0} := by
        have heq : {x : SpacetimeN (m + 1) | ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0} =
            ⋂ j : Fin m, {x : SpacetimeN (m + 1) | 0 < x j.succ 0 - x j.castSucc 0} := by
          ext x; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun j : Fin m ↦
          isOpen_lt continuous_const
            (by fun_prop : Continuous fun x : SpacetimeN (m + 1) ↦ x j.succ 0 - x j.castSucc 0)
      have hV2 : IsOpen {x : SpacetimeN (m + 1) | ∀ j : Fin m,
          0 < (o4EquivN (m + 1) R x) j.succ 0 - (o4EquivN (m + 1) R x) j.castSucc 0} := by
        have heq : {x : SpacetimeN (m + 1) | ∀ j : Fin m,
            0 < (o4EquivN (m + 1) R x) j.succ 0 - (o4EquivN (m + 1) R x) j.castSucc 0} =
            ⋂ j : Fin m, {x : SpacetimeN (m + 1) |
              0 < (o4EquivN (m + 1) R x) j.succ 0 - (o4EquivN (m + 1) R x) j.castSucc 0} := by
          ext x; simp
        rw [heq]
        refine isOpen_iInter_of_finite fun j : Fin m ↦ ?_
        have hcont : Continuous (fun x : SpacetimeN (m + 1) ↦
            (o4EquivN (m + 1) R x) j.succ 0 - (o4EquivN (m + 1) R x) j.castSucc 0) := by
          fun_prop
        exact isOpen_lt continuous_const hcont
      exact hV1.inter hV2
    have hx₀_V : x₀ ∈ V_pos := ⟨hx₀, hRx₀⟩
    have hD_contOn : ContinuousOn D V_pos := by
      refine (hT_cont.comp ((continuous_wickDiff m).comp (o4EquivN (m + 1) R).continuous).continuousOn
        (fun x hx ↦ wickDiff_mem_forwardTubeSet hx.2)).sub
        (hT_cont.comp (continuous_wickDiff m).continuousOn
          (fun x hx ↦ wickDiff_mem_forwardTubeSet hx.1))
    have hD_contAt : ContinuousAt D x₀ := hD_contOn.continuousAt (hV_open.mem_nhds hx₀_V)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hD_contAt ε hε_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hV_open x₀ hx₀_V
    let τ_min : ℝ := Finset.inf' (insert (1 : ℝ)
      (Finset.univ.image (fun j : Fin m ↦ x₀ j.succ 0 - x₀ j.castSucc 0)))
      (Finset.insert_nonempty 1 _) id
    have hτ_pos : 0 < τ_min := by
      dsimp [τ_min]
      rw [Finset.lt_inf'_iff]
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact one_pos
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'
        exact hx₀ j
    have hτ_le : ∀ j : Fin m, τ_min ≤ x₀ j.succ 0 - x₀ j.castSucc 0 := fun j ↦
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    let r : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (τ_min / 3)
    have hr_pos : 0 < r :=
      lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)) (div_pos hτ_pos (by norm_num))
    have hr_δ₁ : r < δ₁ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
    have hr_δ₂ : r < δ₂ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂_pos))
    have hr_τ : r ≤ τ_min / 3 := min_le_right _ _
    let R_ball : ℝ := 1 + 3 * r + 2 * ∑ k : Fin (m + 1), Real.sqrt (euclidNormSq4 (x₀ k))
    have hR_ball_pos : 0 < R_ball := by
      have hsum : 0 ≤ ∑ k : Fin (m + 1), Real.sqrt (euclidNormSq4 (x₀ k)) :=
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      linarith
    let f : Fin (m + 1) → SchwartzMap Spacetime4 ℂ := fun k ↦ cubeBump4D r hr_pos (x₀ k)
    have hf_bdd : ∀ k : Fin (m + 1), ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R_ball ^ 2 := by
      intro k v hv
      have hc : ∀ μ : Fin 4, |v μ - x₀ k μ| < r :=
        cubeBump4DRaw_coord_lt_of_ne_zero hr_pos hv
      have hdiff_sq : euclidNormSq4 (v - x₀ k) ≤ 4 * r ^ 2 := by
        rw [euclidNormSq4_eq]
        simp only [Pi.sub_apply]
        have h0 : (v 0 - x₀ k 0) ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact (hc 0).le)
        have h1 : (v 1 - x₀ k 1) ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact (hc 1).le)
        have h2 : (v 2 - x₀ k 2) ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact (hc 2).le)
        have h3 : (v 3 - x₀ k 3) ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact (hc 3).le)
        linarith
      have hkx₀ : Real.sqrt (euclidNormSq4 (x₀ k)) ≤ ∑ l : Fin (m + 1), Real.sqrt (euclidNormSq4 (x₀ l)) :=
        Finset.single_le_sum (f := fun l : Fin (m + 1) ↦ Real.sqrt (euclidNormSq4 (x₀ l)))
          (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ k)
      have hx₀_sq : euclidNormSq4 (x₀ k) ≤ (∑ l : Fin (m + 1), Real.sqrt (euclidNormSq4 (x₀ l))) ^ 2 := by
        calc euclidNormSq4 (x₀ k) = (Real.sqrt (euclidNormSq4 (x₀ k))) ^ 2 :=
              (Real.sq_sqrt (euclidNormSq4_nonneg _)).symm
          _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hkx₀ 2
      have htri : euclidNormSq4 v ≤ 2 * euclidNormSq4 (v - x₀ k) + 2 * euclidNormSq4 (x₀ k) := by
        calc euclidNormSq4 v = euclidNormSq4 ((v - x₀ k) + x₀ k) := by rw [sub_add_cancel]
          _ ≤ _ := euclidNormSq4_add_le_two_mul _ _
      have hs_nn : 0 ≤ ∑ l : Fin (m + 1), Real.sqrt (euclidNormSq4 (x₀ l)) :=
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      have hR2 : 8 * r ^ 2 + 2 * (∑ l : Fin (m + 1), Real.sqrt (euclidNormSq4 (x₀ l))) ^ 2 ≤ R_ball ^ 2 := by
        dsimp [R_ball]
        nlinarith [hr_pos]
      linarith
    have hf_sep : ∀ i k : Fin (m + 1), i ≠ k → ∀ u v : Spacetime4,
        f i u ≠ 0 → f k v ≠ 0 → (τ_min / 3) ^ 2 ≤ euclidNormSq4 (u - v) := by
      intro i k hik u v hu hv
      have hu0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_pos hu 0)
      have hv0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_pos hv 0)
      have hgap : τ_min / 3 ≤ |u 0 - v 0| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt | hgt
        · have hstep := step_mono_fin (f := fun l ↦ x₀ l 0) hτ_pos.le hτ_le hlt
          rw [abs_of_neg (by linarith [hu0.2, hv0.1, hr_τ, hstep])]
          linarith [hu0.2, hv0.1, hr_τ, hstep]
        · have hstep := step_mono_fin (f := fun l ↦ x₀ l 0) hτ_pos.le hτ_le hgt
          rw [abs_of_pos (by linarith [hu0.1, hv0.2, hr_τ, hstep])]
          linarith [hu0.1, hv0.2, hr_τ, hstep]
      have hsq0 : (τ_min / 3) ^ 2 ≤ (u 0 - v 0) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (div_pos hτ_pos (by norm_num))]; exact hgap)
      rw [euclidNormSq4_eq]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
    let F₀ := schwartzProdOfCpt (m + 1) R_ball f hR_ball_pos hf_bdd
    let F : OffDiagSchwartzSubmodule (m + 1) :=
      ⟨F₀, ⟨τ_min / 3, R_ball,
        schwartzProdOfCpt_isOffDiagWithSep (m + 1) f (div_pos hτ_pos (by norm_num))
          hR_ball_pos hf_bdd hf_sep⟩⟩
    have hsupp_ball : ∀ {x : SpacetimeN (m + 1)}, F₀ x ≠ 0 → dist x x₀ ≤ r := by
      intro x hx
      rw [schwartzProdOfCpt_apply] at hx
      have hfac := Finset.prod_ne_zero_iff.mp hx
      rw [dist_pi_le_iff hr_pos.le]
      intro k
      rw [dist_pi_le_iff hr_pos.le]
      intro μ
      rw [Real.dist_eq]
      exact (cubeBump4DRaw_coord_lt_of_ne_zero hr_pos (hfac k (Finset.mem_univ k)) μ).le
    have hball_V : Metric.closedBall x₀ r ⊆ V_pos := fun x hx ↦
      hδ₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr_δ₂)
    have hF_ord : ∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 :=
      fun x hx ↦ (hball_V (Metric.mem_closedBall.mpr (hsupp_ball hx))).1
    have hFR_ord : ∀ y : SpacetimeN (m + 1), (offDiagO4N (m + 1) (star R) F).1 y ≠ 0 →
        ∀ j : Fin m, 0 < y j.succ 0 - y j.castSucc 0 := by
      intro y hy
      have hx_ne : F₀ (o4EquivN (m + 1) (star R) y) ≠ 0 := hy
      have hx_V := hball_V (Metric.mem_closedBall.mpr (hsupp_ball hx_ne))
      have hy_eq := o4EquivN_apply_star_cancel (m + 1) R y
      simpa [hy_eq] using hx_V.2
    have hbr₁ := hBridge F hF_ord
    have hbr₂ := hBridge (offDiagO4N (m + 1) (star R) F) hFR_ord
    have ho4_eq := hS_o4 (star R) F
    -- Change of variables in `hbr₂` along `y = o4EquivN (m + 1) R x`.
    have hmp := Aperanton.Peristrophe.measurePreserving_o4EquivN (m + 1) R
    have hchg : (∫ y : SpacetimeN (m + 1),
        (offDiagO4N (m + 1) (star R) F).1 y * T (wickDiff m y)) =
        ∫ x : SpacetimeN (m + 1), F₀ x * T (wickDiff m (o4EquivN (m + 1) R x)) := by
      have hc := MeasurePreserving.integral_comp'
        (f := (o4EquivN (m + 1) R).toHomeomorph.toMeasurableEquiv)
        hmp (fun y : SpacetimeN (m + 1) ↦ (offDiagO4N (m + 1) (star R) F).1 y * T (wickDiff m y))
      rw [← hc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change F₀ (o4EquivN (m + 1) (star R) (o4EquivN (m + 1) R x)) *
        T (wickDiff m (o4EquivN (m + 1) R x)) = _
      rw [o4EquivN_star_apply_cancel]
    -- Integrability of both compactly-supported continuous products.
    have hint_prod : ∀ G : SpacetimeN (m + 1) → ℂ, ContinuousOn G V_pos →
        Integrable (fun x ↦ F₀ x * G x) volume := by
      intro G hG_cont
      have hcont : Continuous (fun x ↦ F₀ x * G x) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ V_pos
        · exact (F₀.continuous.continuousOn.mul hG_cont).continuousAt (hV_open.mem_nhds hz)
        · have hz_out : z ∈ (Metric.closedBall x₀ r)ᶜ := fun hmem ↦ hz (hball_V hmem)
          have hzero : ContinuousOn (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) (Metric.closedBall x₀ r)ᶜ :=
            continuousOn_const
          have heq_on : Set.EqOn (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) (fun x ↦ F₀ x * G x)
              (Metric.closedBall x₀ r)ᶜ := by
            intro w hw
            have hFw : F₀ w = 0 := by
              by_contra hne'
              exact hw (Metric.mem_closedBall.mpr (hsupp_ball hne'))
            simp [hFw]
          exact (hzero.congr heq_on.symm).continuousAt
            (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_out)
      have hcpt : HasCompactSupport (fun x ↦ F₀ x * G x) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r) ?_
        intro w hw
        rw [Function.mem_support] at hw
        have hFw : F₀ w ≠ 0 := fun h0 ↦ hw (by simp [h0])
        exact Metric.mem_closedBall.mpr (hsupp_ball hFw)
      exact hcont.integrable_of_hasCompactSupport hcpt
    have hint₁ : Integrable (fun x ↦ F₀ x * T (wickDiff m x)) volume :=
      hint_prod _ (hT_cont.comp (continuous_wickDiff m).continuousOn
        (fun x hx ↦ wickDiff_mem_forwardTubeSet hx.1))
    have hint₂ : Integrable (fun x ↦ F₀ x * T (wickDiff m (o4EquivN (m + 1) R x))) volume :=
      hint_prod _ (hT_cont.comp ((continuous_wickDiff m).comp (o4EquivN (m + 1) R).continuous).continuousOn
        (fun x hx ↦ wickDiff_mem_forwardTubeSet hx.2))
    have hsub_FD : (fun x ↦ F₀ x * D x) =
        fun x ↦ F₀ x * T (wickDiff m (o4EquivN (m + 1) R x)) - F₀ x * T (wickDiff m x) := by
      funext x
      dsimp [D]
      ring
    have hint_FD : Integrable (fun x ↦ F₀ x * D x) volume := by
      rw [hsub_FD]
      exact hint₂.sub hint₁
    have hint_D : ∫ x : SpacetimeN (m + 1), F₀ x * D x = 0 := by
      rw [hsub_FD, integral_sub hint₂ hint₁, ← hchg, ← hbr₂, ho4_eq, hbr₁]
      exact sub_self _
    -- Nonnegativity and strict positivity of `∫ F₀`.
    have hF₀_real : ∀ x : SpacetimeN (m + 1),
        F₀ x = ((∏ k : Fin (m + 1), (f k (x k)).re : ℝ) : ℂ) := by
      intro x
      rw [schwartzProdOfCpt_apply, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      exact Complex.ext rfl (cubeBump4D_im_eq_zero r hr_pos (x₀ k) (x k))
    have hF₀_re_nonneg : ∀ x : SpacetimeN (m + 1), 0 ≤ (F₀ x).re := by
      intro x
      rw [hF₀_real x, Complex.ofReal_re]
      exact Finset.prod_nonneg fun k _ ↦ cubeBump4D_re_nonneg r hr_pos (x₀ k) (x k)
    have hF₀_norm_eq : ∀ x : SpacetimeN (m + 1), ‖F₀ x‖ = (F₀ x).re := by
      intro x
      rw [hF₀_real x, Complex.norm_real, Real.norm_of_nonneg]
      · exact (Complex.ofReal_re _).symm
      · exact Finset.prod_nonneg fun k _ ↦ cubeBump4D_re_nonneg r hr_pos (x₀ k) (x k)
    let I_pos : ℝ := (∫ x : SpacetimeN (m + 1), F₀ x).re
    have hI_pos : 0 < I_pos := by
      dsimp [I_pos]
      rw [Aperanton.ClaySpecTrivialCore4D.integral_prodOfCpt (m + 1) R_ball hR_ball_pos f hf_bdd]
      have hfac_real : ∀ k : Fin (m + 1),
          (∫ v : Spacetime4, f k v) = (((∫ v : Spacetime4, f k v).re : ℝ) : ℂ) := by
        intro k
        refine Complex.ext rfl ?_
        have him : ∀ v : Spacetime4, (f k v).im = 0 := cubeBump4D_im_eq_zero r hr_pos (x₀ k)
        have h := (Complex.imCLM.integral_comp_comm ((f k).integrable (μ := volume))).symm
        simpa [Complex.imCLM_apply, him] using h
      have hprod_eq : (∏ k : Fin (m + 1), ∫ v : Spacetime4, f k v) =
          ((∏ k : Fin (m + 1), (∫ v : Spacetime4, f k v).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun k _ ↦ hfac_real k
      rw [hprod_eq, Complex.ofReal_re]
      exact Finset.prod_pos fun k _ ↦ cubeBump_integral_re_pos r hr_pos (x₀ k)
    have hint_F₀_eq : (∫ x : SpacetimeN (m + 1), F₀ x) = (I_pos : ℂ) := by
      refine Complex.ext rfl ?_
      have him : ∀ x : SpacetimeN (m + 1), (F₀ x).im = 0 := fun x ↦ by
        rw [hF₀_real x, Complex.ofReal_im]
      have h := (Complex.imCLM.integral_comp_comm (F₀.integrable (μ := volume))).symm
      simpa [Complex.imCLM_apply, him] using h
    have hint_F₀_norm : ∫ x : SpacetimeN (m + 1), ‖F₀ x‖ = I_pos := by
      have h1 : (∫ x : SpacetimeN (m + 1), ‖F₀ x‖) = ∫ x : SpacetimeN (m + 1), (F₀ x).re :=
        integral_congr_ae (Filter.Eventually.of_forall hF₀_norm_eq)
      rw [h1]
      have h2 := (Complex.reCLM.integral_comp_comm (F₀.integrable (μ := volume))).symm
      simpa [I_pos, Complex.reCLM_apply] using h2.symm
    have hsplit : (fun x ↦ F₀ x * (D x₀ - D x)) =
        fun x ↦ F₀ x * D x₀ - F₀ x * D x := funext fun _ ↦ mul_sub _ _ _
    have hint_diff : Integrable (fun x ↦ F₀ x * (D x₀ - D x)) volume := by
      rw [hsplit]
      exact ((F₀.integrable (μ := volume)).mul_const (D x₀)).sub hint_FD
    have hconst_int : ∫ x : SpacetimeN (m + 1), F₀ x * (D x₀ - D x) = (I_pos : ℂ) * D x₀ := by
      rw [hsplit, integral_sub ((F₀.integrable (μ := volume)).mul_const (D x₀)) hint_FD,
        integral_mul_const, hint_F₀_eq, hint_D, sub_zero]
    have hnorm_lhs : ‖(I_pos : ℂ) * D x₀‖ = I_pos * ‖D x₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hI_pos.le]
    have hpt_le : ∀ x : SpacetimeN (m + 1), ‖F₀ x * (D x₀ - D x)‖ ≤ ‖F₀ x‖ * ε := by
      intro x
      by_cases hx : F₀ x = 0
      · simp [hx]
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hd : dist x x₀ < δ₁ := lt_of_le_of_lt (hsupp_ball hx) hr_δ₁
        have hlt := hδ₁ hd
        rw [dist_eq_norm, norm_sub_rev] at hlt
        exact hlt.le
    have hint_le : ‖∫ x : SpacetimeN (m + 1), F₀ x * (D x₀ - D x)‖ ≤ I_pos * ε := by
      calc ‖∫ x : SpacetimeN (m + 1), F₀ x * (D x₀ - D x)‖
          ≤ ∫ x : SpacetimeN (m + 1), ‖F₀ x * (D x₀ - D x)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : SpacetimeN (m + 1), ‖F₀ x‖ * ε :=
            integral_mono hint_diff.norm ((F₀.integrable (μ := volume)).norm.mul_const ε) hpt_le
        _ = (∫ x : SpacetimeN (m + 1), ‖F₀ x‖) * ε := integral_mul_const ε _
        _ = I_pos * ε := by rw [hint_F₀_norm]
    rw [hconst_int, hnorm_lhs] at hint_le
    dsimp [ε] at hint_le
    nlinarith [hI_pos, hDx₀_pos]

/-- **FULL LORENTZ CONTINUATION OF `tubeFn` FROM EUCLIDEAN `O(4)` SCHWINGER BRIDGE (`P4`):**
    Any jointly holomorphic `T` on `ForwardTubeSet m` bridging an `O(4)`-invariant off-diagonal
    Schwinger functional `S` on positive-time-ordered test functions is invariant under all of
    `ProperOrthochronousLorentz4` on `ForwardTubeSet m`. -/
theorem tubeFn_lorentz_of_schwinger_bridge {m : ℕ}
    {S : OffDiagSchwartzSubmodule (m + 1) →ₗ[ℂ] ℂ}
    {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hS_o4 : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule (m + 1)),
      S (offDiagO4N (m + 1) R F) = S F)
    (hBridge : ∀ F : OffDiagSchwartzSubmodule (m + 1),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      S F = ∫ x : SpacetimeN (m + 1), F.1 x * T (wickDiff m x))
    (Λ : ProperOrthochronousLorentz4) {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    T (lorentzTubeAct m Λ ζ) = T ζ :=
  tubeFn_lorentz_of_holo_and_wick_o4 hT_holo
    (fun R x hx hRx ↦ wickDiff_o4_eq_of_schwinger_bridge hT_holo.continuousOn hS_o4 hBridge R x hx hRx)
    Λ ζ hζ

/-! ## Part 3A. Tempered Cone Boundary Values & Spacelike Locality Reduction (`P5`) -/

/-- Strict radial forward-cone gap `y_0 - √(y_1^2 + y_2^2 + y_3^2)`. -/
def coneGap4D (y : Spacetime4) : ℝ :=
  y 0 - Real.sqrt ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2)

lemma coneGap4D_pos {y : Spacetime4} (hy : y ∈ ForwardCone4D) : 0 < coneGap4D y := by
  unfold coneGap4D
  have h1 : Real.sqrt ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) < y 0 := by
    rw [← Real.sqrt_sq hy.1.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h2 := hy.2
    unfold minkowskiSq4 at h2
    linarith
  linarith

lemma continuous_coneGap4D : Continuous coneGap4D := by
  unfold coneGap4D
  fun_prop

lemma closedForwardCone4D_coord_abs_le {p : Spacetime4} (hp : p ∈ ClosedForwardCone4D)
    (μ : Fin 4) : |p μ| ≤ p 0 := by
  fin_cases μ
  · exact le_of_eq (abs_of_nonneg hp.1)
  · have h : (p 1) ^ 2 ≤ (p 0) ^ 2 := by
      have hm := hp.2; unfold minkowskiSq4 at hm
      nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
    have habs : |p 1| ≤ |p 0| := sq_le_sq.mp h
    rwa [abs_of_nonneg hp.1] at habs
  · have h : (p 2) ^ 2 ≤ (p 0) ^ 2 := by
      have hm := hp.2; unfold minkowskiSq4 at hm
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 3)]
    have habs : |p 2| ≤ |p 0| := sq_le_sq.mp h
    rwa [abs_of_nonneg hp.1] at habs
  · have h : (p 3) ^ 2 ≤ (p 0) ^ 2 := by
      have hm := hp.2; unfold minkowskiSq4 at hm
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have habs : |p 3| ≤ |p 0| := sq_le_sq.mp h
    rwa [abs_of_nonneg hp.1] at habs

lemma closedForwardCone4D_norm_le_sum_zero {m : ℕ} {p : SpacetimeN m}
    (hp : ∀ j : Fin m, p j ∈ ClosedForwardCone4D) :
    ‖p‖ ≤ ∑ j : Fin m, p j 0 := by
  have hsum_nn : 0 ≤ ∑ j : Fin m, p j 0 := Finset.sum_nonneg fun j _ ↦ (hp j).1
  rw [pi_norm_le_iff_of_nonneg hsum_nn]
  intro j
  rw [pi_norm_le_iff_of_nonneg hsum_nn]
  intro μ
  rw [Real.norm_eq_abs]
  exact (closedForwardCone4D_coord_abs_le (hp j) μ).trans
    (Finset.single_le_sum (fun k _ ↦ (hp k).1) (Finset.mem_univ j))

/-- Elementary polynomial-vs-exponential bound: `t^k exp(-c t) ≤ (k / c)^k` for `c > 0, t ≥ 0`. -/
lemma pow_mul_exp_neg_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (k : ℕ) :
    t ^ k * Real.exp (-c * t) ≤ ((k : ℝ) / c) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have hk_real : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hstep : c * t / (k : ℝ) ≤ Real.exp (c * t / (k : ℝ)) :=
      (by linarith : c * t / (k : ℝ) ≤ c * t / (k : ℝ) + 1).trans (Real.add_one_le_exp _)
    have hpow : (c * t / (k : ℝ)) ^ k ≤ Real.exp (c * t) := by
      calc (c * t / (k : ℝ)) ^ k
          ≤ (Real.exp (c * t / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hstep k
        _ = Real.exp ((k : ℝ) * (c * t / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (c * t) := by congr 1; field_simp [hk_real.ne']
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-c * t)).le
    have hzero : c * t + -c * t = 0 := by ring
    rw [← Real.exp_add, hzero, Real.exp_zero] at hmul
    have hdiv : (c / (k : ℝ)) ^ k * (t ^ k * Real.exp (-c * t)) ≤ 1 := by
      calc (c / (k : ℝ)) ^ k * (t ^ k * Real.exp (-c * t))
          = (c * t / (k : ℝ)) ^ k * Real.exp (-c * t) := by
            rw [← mul_assoc, ← mul_pow]; congr 2; ring
        _ ≤ 1 := hmul
    have hc_k_pos : 0 < ((k : ℝ) / c) ^ k := pow_pos (div_pos hk_real hc) k
    have hmul2 := mul_le_mul_of_nonneg_left hdiv hc_k_pos.le
    have hcancel : ((k : ℝ) / c) ^ k * (c / (k : ℝ)) ^ k = 1 := by
      rw [← mul_pow]
      have h1 : (k : ℝ) / c * (c / (k : ℝ)) = 1 := by field_simp [hc.ne', hk_real.ne']
      rw [h1, one_pow]
    rwa [← mul_assoc, hcancel, one_mul, mul_one] at hmul2

/-- Complex bilinear Minkowski pairing `p_0 w_0 - p_1 w_1 - p_2 w_2 - p_3 w_3`. -/
def complexMinkowskiInner4 (p : Spacetime4) (w : Fin 4 → ℂ) : ℂ :=
  (p 0 : ℂ) * w 0 - (p 1 : ℂ) * w 1 - (p 2 : ℂ) * w 2 - (p 3 : ℂ) * w 3

lemma re_mul_I_complexMinkowskiInner4 (p : Spacetime4) (w : Fin 4 → ℂ) :
    (Complex.I * complexMinkowskiInner4 p w).re = -minkowskiInner4 p (imVec4 w) := by
  unfold complexMinkowskiInner4 minkowskiInner4 imVec4
  simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im]

/-- Continuous `ℂ`-linear phase map `ζ ↦ I * ∑_j complexMinkowskiInner4 (p j) (ζ j)`. -/
def tubePhaseCLM (m : ℕ) (p : SpacetimeN m) : (Fin m → Fin 4 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ ↦ Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (ζ j)
      map_add' := fun ζ₁ ζ₂ ↦ by
        simp only [complexMinkowskiInner4, Pi.add_apply]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      map_smul' := fun c ζ ↦ by
        simp only [complexMinkowskiInner4, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc Complex.I * ∑ j : Fin m,
              ((p j 0 : ℂ) * (c * ζ j 0) - (p j 1 : ℂ) * (c * ζ j 1) -
               (p j 2 : ℂ) * (c * ζ j 2) - (p j 3 : ℂ) * (c * ζ j 3))
            = Complex.I * ∑ j : Fin m, c * complexMinkowskiInner4 (p j) (ζ j) := by
                congr 1; refine Finset.sum_congr rfl fun j _ ↦ by unfold complexMinkowskiInner4; ring
          _ = c * (Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (ζ j)) := by
                rw [← Finset.mul_sum]; ring }

lemma norm_tubePhaseCLM_le (m : ℕ) (p : SpacetimeN m) :
    ‖tubePhaseCLM m p‖ ≤ 4 * (m : ℝ) * ‖p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ ↦ ?_
  change ‖Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (ζ j)‖ ≤
    4 * (m : ℝ) * ‖p‖ * ‖ζ‖
  rw [norm_mul, Complex.norm_I, one_mul]
  calc ‖∑ j : Fin m, complexMinkowskiInner4 (p j) (ζ j)‖
      ≤ ∑ j : Fin m, ‖complexMinkowskiInner4 (p j) (ζ j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin m, 4 * ‖p‖ * ‖ζ‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpj : ∀ μ : Fin 4, ‖(p j μ : ℂ)‖ ≤ ‖p‖ := fun μ ↦ by
          rw [Complex.norm_real]
          exact (norm_le_pi_norm (p j) μ).trans (norm_le_pi_norm p j)
        have hζj : ∀ μ : Fin 4, ‖ζ j μ‖ ≤ ‖ζ‖ := fun μ ↦
          (norm_le_pi_norm (ζ j) μ).trans (norm_le_pi_norm ζ j)
        have hterm : ∀ μ : Fin 4, ‖(p j μ : ℂ) * ζ j μ‖ ≤ ‖p‖ * ‖ζ‖ := fun μ ↦ by
          rw [norm_mul]
          exact mul_le_mul (hpj μ) (hζj μ) (norm_nonneg _) (norm_nonneg _)
        unfold complexMinkowskiInner4
        calc ‖(p j 0 : ℂ) * ζ j 0 - (p j 1 : ℂ) * ζ j 1 -
              (p j 2 : ℂ) * ζ j 2 - (p j 3 : ℂ) * ζ j 3‖
            ≤ ‖(p j 0 : ℂ) * ζ j 0 - (p j 1 : ℂ) * ζ j 1 - (p j 2 : ℂ) * ζ j 2‖ +
              ‖(p j 3 : ℂ) * ζ j 3‖ := norm_sub_le _ _
          _ ≤ ‖(p j 0 : ℂ) * ζ j 0 - (p j 1 : ℂ) * ζ j 1‖ +
              ‖(p j 2 : ℂ) * ζ j 2‖ + ‖(p j 3 : ℂ) * ζ j 3‖ := by
              linarith [norm_sub_le ((p j 0 : ℂ) * ζ j 0 - (p j 1 : ℂ) * ζ j 1) ((p j 2 : ℂ) * ζ j 2)]
          _ ≤ ‖(p j 0 : ℂ) * ζ j 0‖ + ‖(p j 1 : ℂ) * ζ j 1‖ +
              ‖(p j 2 : ℂ) * ζ j 2‖ + ‖(p j 3 : ℂ) * ζ j 3‖ := by
              linarith [norm_sub_le ((p j 0 : ℂ) * ζ j 0) ((p j 1 : ℂ) * ζ j 1)]
          _ ≤ 4 * ‖p‖ * ‖ζ‖ := by linarith [hterm 0, hterm 1, hterm 2, hterm 3]
    _ = 4 * (m : ℝ) * ‖p‖ * ‖ζ‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

lemma norm_cexp_tubePhaseCLM (m : ℕ) (p : SpacetimeN m) (ζ : Fin m → Fin 4 → ℂ) :
    ‖Complex.exp (tubePhaseCLM m p ζ)‖ =
      Real.exp (-∑ j : Fin m, minkowskiInner4 (p j) (imVec4 (ζ j))) := by
  rw [Complex.norm_exp]
  congr 1
  change (Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (ζ j)).re = _
  rw [Finset.mul_sum, Complex.re_sum]
  simp_rw [re_mul_I_complexMinkowskiInner4, Finset.sum_neg_distrib]

/-- Canonical continuous linear equivalence `SpacetimeN n ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin 4)`. -/
def spacetimeToEuclid (n : ℕ) : SpacetimeN n ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 (fun idx : Fin n × Fin 4 ↦ x idx.1 idx.2)
      invFun := fun v i μ ↦ (WithLp.ofLp v) (i, μ)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Canonical measurable equivalence `(Fin n × Fin 4 → ℝ) ≃ᵐ SpacetimeN n`. -/
def flatToSpacetimeMeasEquiv (n : ℕ) : (Fin n × Fin 4 → ℝ) ≃ᵐ SpacetimeN n where
  toFun w i μ := w (i, μ)
  invFun x idx := x idx.1 idx.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun i ↦
    Measurable.of_eval fun μ ↦ measurable_pi_apply (i, μ)
  measurable_invFun := Measurable.of_eval fun idx : Fin n × Fin 4 ↦
    (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)

lemma measurePreserving_flatToSpacetime (n : ℕ) :
    MeasurePreserving (flatToSpacetimeMeasEquiv n) volume volume := by
  induction n with
  | zero =>
    refine ⟨(flatToSpacetimeMeasEquiv 0).measurable, ?_⟩
    rw [MeasureTheory.Measure.volume_pi_eq_dirac (0 : Fin 0 × Fin 4 → ℝ),
      MeasureTheory.Measure.volume_pi_eq_dirac (0 : SpacetimeN 0),
      Measure.map_dirac' (flatToSpacetimeMeasEquiv 0).measurable]
    congr 1
  | succ n ih =>
    let eIdx : Fin 4 ⊕ (Fin n × Fin 4) ≃ Fin (n + 1) × Fin 4 :=
      { toFun := Sum.elim (fun μ ↦ (0, μ)) (fun p ↦ (p.1.succ, p.2))
        invFun := fun q ↦ Fin.cases (Sum.inl q.2) (fun j ↦ Sum.inr (j, q.2)) q.1
        left_inv := fun s ↦ by cases s <;> simp
        right_inv := fun q ↦ by
          rcases q with ⟨i, μ⟩
          cases i using Fin.cases <;> simp }
    let eLeft : (Fin (n + 1) × Fin 4 → ℝ) ≃ᵐ Spacetime4 × (Fin n × Fin 4 → ℝ) :=
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) × Fin 4 ↦ ℝ) eIdx).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 4 ⊕ (Fin n × Fin 4) ↦ ℝ))
    have hmp_left : MeasurePreserving eLeft volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) × Fin 4 ↦ ℝ) eIdx).symm.trans
        (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 4 ⊕ (Fin n × Fin 4) ↦ ℝ))
    let eRight : SpacetimeN (n + 1) ≃ᵐ Spacetime4 × SpacetimeN n :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Spacetime4) 0
    have hmp_right : MeasurePreserving eRight volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Spacetime4) 0
    have hmp_comp : MeasurePreserving
        (eRight.symm ∘ Prod.map id (flatToSpacetimeMeasEquiv n) ∘ eLeft) volume volume :=
      hmp_right.symm.comp (((MeasurePreserving.id volume).prod ih).comp hmp_left)
    have hfun_eq : (flatToSpacetimeMeasEquiv (n + 1) : (Fin (n + 1) × Fin 4 → ℝ) → SpacetimeN (n + 1)) =
        eRight.symm ∘ Prod.map id (flatToSpacetimeMeasEquiv n) ∘ eLeft := by
      funext w i μ
      cases i using Fin.cases <;> rfl
    rwa [← hfun_eq] at hmp_comp

/-- Volume-preserving integral identity between `EuclideanSpace ℝ (Fin n × Fin 4)` and `SpacetimeN n`. -/
lemma integral_euclideanSpace_eq_spacetimeN (n : ℕ)
    (G : EuclideanSpace ℝ (Fin n × Fin 4) → ℂ) :
    ∫ u : EuclideanSpace ℝ (Fin n × Fin 4), G u =
      ∫ x : SpacetimeN n, G (spacetimeToEuclid n x) := by
  have hlp := (PiLp.volume_preserving_toLp (Fin n × Fin 4)).integral_comp'
    (f := MeasurableEquiv.toLp 2 (Fin n × Fin 4 → ℝ)) G
  have hfl := (measurePreserving_flatToSpacetime n).symm.integral_comp'
    (fun w : Fin n × Fin 4 → ℝ ↦ G (WithLp.toLp 2 w))
  exact hlp.symm.trans hfl.symm

/-- Dual Minkowski difference frequency vector in `(m + 1)`-point configuration space. -/
def dualDiffQVec (m : ℕ) (p : SpacetimeN m) (i : Fin (m + 1)) (μ : Fin 4) : ℝ :=
  (∑ j : Fin m, if j.succ = i then Matrix.mulVec minkowskiEta4 (p j) μ else 0) -
  (∑ j : Fin m, if j.castSucc = i then Matrix.mulVec minkowskiEta4 (p j) μ else 0)

def dualDiffFreq (m : ℕ) : SpacetimeN m →L[ℝ] EuclideanSpace ℝ (Fin (m + 1) × Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ -(2 * Real.pi)⁻¹ • spacetimeToEuclid (m + 1) (dualDiffQVec m p)
      map_add' := fun p₁ p₂ ↦ by
        ext ⟨i, μ⟩
        change -(2 * Real.pi)⁻¹ * dualDiffQVec m (p₁ + p₂) i μ =
          -(2 * Real.pi)⁻¹ * dualDiffQVec m p₁ i μ + -(2 * Real.pi)⁻¹ * dualDiffQVec m p₂ i μ
        unfold dualDiffQVec
        have hadd : ∀ j : Fin m,
            Matrix.mulVec minkowskiEta4 ((p₁ + p₂) j) μ =
              Matrix.mulVec minkowskiEta4 (p₁ j) μ + Matrix.mulVec minkowskiEta4 (p₂ j) μ :=
          fun j ↦ congrFun (Matrix.mulVec_add minkowskiEta4 (p₁ j) (p₂ j)) μ
        simp_rw [hadd]
        have hs1 : (∑ j : Fin m, if j.succ = i then
              Matrix.mulVec minkowskiEta4 (p₁ j) μ + Matrix.mulVec minkowskiEta4 (p₂ j) μ else 0) =
            (∑ j : Fin m, if j.succ = i then Matrix.mulVec minkowskiEta4 (p₁ j) μ else 0) +
            (∑ j : Fin m, if j.succ = i then Matrix.mulVec minkowskiEta4 (p₂ j) μ else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        have hs2 : (∑ j : Fin m, if j.castSucc = i then
              Matrix.mulVec minkowskiEta4 (p₁ j) μ + Matrix.mulVec minkowskiEta4 (p₂ j) μ else 0) =
            (∑ j : Fin m, if j.castSucc = i then Matrix.mulVec minkowskiEta4 (p₁ j) μ else 0) +
            (∑ j : Fin m, if j.castSucc = i then Matrix.mulVec minkowskiEta4 (p₂ j) μ else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        rw [hs1, hs2]
        ring
      map_smul' := fun c p ↦ by
        ext ⟨i, μ⟩
        change -(2 * Real.pi)⁻¹ * dualDiffQVec m (c • p) i μ =
          c * (-(2 * Real.pi)⁻¹ * dualDiffQVec m p i μ)
        unfold dualDiffQVec
        have hsmul : ∀ j : Fin m,
            Matrix.mulVec minkowskiEta4 ((c • p) j) μ = c * Matrix.mulVec minkowskiEta4 (p j) μ :=
          fun j ↦ congrFun (Matrix.mulVec_smul minkowskiEta4 c (p j)) μ
        simp_rw [hsmul]
        have hs1 : (∑ j : Fin m, if j.succ = i then c * Matrix.mulVec minkowskiEta4 (p j) μ else 0) =
            c * ∑ j : Fin m, if j.succ = i then Matrix.mulVec minkowskiEta4 (p j) μ else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        have hs2 : (∑ j : Fin m, if j.castSucc = i then c * Matrix.mulVec minkowskiEta4 (p j) μ else 0) =
            c * ∑ j : Fin m, if j.castSucc = i then Matrix.mulVec minkowskiEta4 (p j) μ else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        rw [hs1, hs2]
        ring }

lemma inner_spacetimeToEuclid_dualDiffFreq (m : ℕ) (x : SpacetimeN (m + 1)) (p : SpacetimeN m) :
    -2 * Real.pi * inner ℝ (spacetimeToEuclid (m + 1) x) (dualDiffFreq m p) =
      ∑ j : Fin m, minkowskiInner4 (p j) (x j.succ - x j.castSucc) := by
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have h1 : (∑ idx : Fin (m + 1) × Fin 4,
      (dualDiffFreq m p).ofLp idx * (spacetimeToEuclid (m + 1) x).ofLp idx) =
      -(2 * Real.pi)⁻¹ * ∑ i : Fin (m + 1), ∑ μ : Fin 4, x i μ * dualDiffQVec m p i μ := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    change (-(2 * Real.pi)⁻¹ * dualDiffQVec m p i μ) * x i μ =
      -(2 * Real.pi)⁻¹ * (x i μ * dualDiffQVec m p i μ)
    ring
  rw [h1]
  have hcancel : -2 * Real.pi * (-(2 * Real.pi)⁻¹ *
      ∑ i : Fin (m + 1), ∑ μ : Fin 4, x i μ * dualDiffQVec m p i μ) =
      ∑ i : Fin (m + 1), ∑ μ : Fin 4, x i μ * dualDiffQVec m p i μ := by
    field_simp [hpi_ne]
  rw [hcancel]
  calc (∑ i : Fin (m + 1), ∑ μ : Fin 4, x i μ * dualDiffQVec m p i μ)
      = ∑ μ : Fin 4, ∑ i : Fin (m + 1), x i μ * dualDiffQVec m p i μ := Finset.sum_comm
    _ = ∑ μ : Fin 4, ∑ j : Fin m,
          Matrix.mulVec minkowskiEta4 (p j) μ * (x j.succ μ - x j.castSucc μ) := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        unfold dualDiffQVec
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        have ha : (∑ i : Fin (m + 1), ∑ j : Fin m,
            x i μ * (if j.succ = i then Matrix.mulVec minkowskiEta4 (p j) μ else 0)) =
            ∑ j : Fin m, Matrix.mulVec minkowskiEta4 (p j) μ * x j.succ μ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsub : (∑ i : Fin (m + 1),
              x i μ * (if j.succ = i then Matrix.mulVec minkowskiEta4 (p j) μ else 0)) =
              ∑ i : Fin (m + 1), if i = j.succ then Matrix.mulVec minkowskiEta4 (p j) μ * x i μ else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h : j.succ = i
            · subst h; simp [mul_comm]
            · have h' : i ≠ j.succ := fun heq ↦ h heq.symm
              simp [h, h']
          rw [hsub, Finset.sum_ite_eq']
          simp
        have hb : (∑ i : Fin (m + 1), ∑ j : Fin m,
            x i μ * (if j.castSucc = i then Matrix.mulVec minkowskiEta4 (p j) μ else 0)) =
            ∑ j : Fin m, Matrix.mulVec minkowskiEta4 (p j) μ * x j.castSucc μ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsub : (∑ i : Fin (m + 1),
              x i μ * (if j.castSucc = i then Matrix.mulVec minkowskiEta4 (p j) μ else 0)) =
              ∑ i : Fin (m + 1), if i = j.castSucc then Matrix.mulVec minkowskiEta4 (p j) μ * x i μ else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h : j.castSucc = i
            · subst h; simp [mul_comm]
            · have h' : i ≠ j.castSucc := fun heq ↦ h heq.symm
              simp [h, h']
          rw [hsub, Finset.sum_ite_eq']
          simp
        rw [ha, hb, ← Finset.sum_sub_distrib]
    _ = ∑ j : Fin m, ∑ μ : Fin 4,
          Matrix.mulVec minkowskiEta4 (p j) μ * (x j.succ μ - x j.castSucc μ) := Finset.sum_comm
    _ = ∑ j : Fin m, minkowskiInner4 (p j) (x j.succ - x j.castSucc) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [minkowskiInner4, minkowskiEta4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
          Fin.sum_univ_four]
        ring

lemma dualDiffQVec_telescope (m : ℕ) (p : SpacetimeN m) (j : Fin m) (μ : Fin 4) :
    (∑ i : Fin (m + 1), if i.1 ≤ j.1 then dualDiffQVec m p i μ else 0) =
      -Matrix.mulVec minkowskiEta4 (p j) μ := by
  unfold dualDiffQVec
  have hsplit : (∑ i : Fin (m + 1), if i.1 ≤ j.1 then
        ((∑ k : Fin m, if k.succ = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) -
         (∑ k : Fin m, if k.castSucc = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0)) else 0) =
      (∑ i : Fin (m + 1), ∑ k : Fin m,
        if i.1 ≤ j.1 ∧ k.succ = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) -
      (∑ i : Fin (m + 1), ∑ k : Fin m,
        if i.1 ≤ j.1 ∧ k.castSucc = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i.1 ≤ j.1
    · simp [hij]
    · simp [hij]
  have hcomm1 : (∑ i : Fin (m + 1), ∑ k : Fin m,
        if i.1 ≤ j.1 ∧ k.succ = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) =
      ∑ k : Fin m, ∑ i : Fin (m + 1),
        if i.1 ≤ j.1 ∧ k.succ = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0 := Finset.sum_comm
  have hcomm2 : (∑ i : Fin (m + 1), ∑ k : Fin m,
        if i.1 ≤ j.1 ∧ k.castSucc = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) =
      ∑ k : Fin m, ∑ i : Fin (m + 1),
        if i.1 ≤ j.1 ∧ k.castSucc = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0 := Finset.sum_comm
  rw [hsplit, hcomm1, hcomm2, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin m,
      ((∑ i : Fin (m + 1), if i.1 ≤ j.1 ∧ k.succ = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) -
       (∑ i : Fin (m + 1), if i.1 ≤ j.1 ∧ k.castSucc = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0)) =
      if k = j then -Matrix.mulVec minkowskiEta4 (p j) μ else 0 := by
    intro k
    have hs1 : (∑ i : Fin (m + 1), if i.1 ≤ j.1 ∧ k.succ = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) =
        if k.1 + 1 ≤ j.1 then Matrix.mulVec minkowskiEta4 (p k) μ else 0 := by
      have heq : (fun i : Fin (m + 1) ↦ if i.1 ≤ j.1 ∧ k.succ = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) =
          fun i : Fin (m + 1) ↦ if i = k.succ then (if k.1 + 1 ≤ j.1 then Matrix.mulVec minkowskiEta4 (p k) μ else 0) else 0 := by
        funext i
        by_cases hik : i = k.succ
        · subst hik; simp
        · have hik' : k.succ ≠ i := fun h ↦ hik h.symm
          simp [hik, hik']
      rw [heq, Finset.sum_ite_eq']
      simp
    have hs2 : (∑ i : Fin (m + 1), if i.1 ≤ j.1 ∧ k.castSucc = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) =
        if k.1 ≤ j.1 then Matrix.mulVec minkowskiEta4 (p k) μ else 0 := by
      have heq : (fun i : Fin (m + 1) ↦ if i.1 ≤ j.1 ∧ k.castSucc = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) =
          fun i : Fin (m + 1) ↦ if i = k.castSucc then (if k.1 ≤ j.1 then Matrix.mulVec minkowskiEta4 (p k) μ else 0) else 0 := by
        funext i
        by_cases hik : i = k.castSucc
        · subst hik; simp
        · have hik' : k.castSucc ≠ i := fun h ↦ hik h.symm
          simp [hik, hik']
      rw [heq, Finset.sum_ite_eq']
      simp
    rw [hs1, hs2]
    by_cases hkj : k = j
    · subst hkj
      have h1 : ¬(k.1 + 1 ≤ k.1) := by omega
      simp [h1]
    · have hk_ne : k.1 ≠ j.1 := Fin.val_ne_of_ne hkj
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have h1 : k.1 + 1 ≤ j.1 := hlt
        have h2 : k.1 ≤ j.1 := by omega
        simp [hkj, h1, h2]
      · have h1 : ¬(k.1 + 1 ≤ j.1) := by omega
        have h2 : ¬(k.1 ≤ j.1) := by omega
        simp [hkj, h1, h2]
  have hsum_eq : (∑ k : Fin m,
      ((∑ i : Fin (m + 1), if i.1 ≤ j.1 ∧ k.succ = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0) -
       (∑ i : Fin (m + 1), if i.1 ≤ j.1 ∧ k.castSucc = i then Matrix.mulVec minkowskiEta4 (p k) μ else 0))) =
      ∑ k : Fin m, if k = j then -Matrix.mulVec minkowskiEta4 (p j) μ else 0 :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  have hite : (∑ k : Fin m, if k = j then -Matrix.mulVec minkowskiEta4 (p j) μ else 0) =
      -Matrix.mulVec minkowskiEta4 (p j) μ := by simp
  exact hsum_eq.trans hite

lemma norm_le_dualDiffFreq (m : ℕ) (p : SpacetimeN m) :
    ‖p‖ ≤ ((m + 1 : ℝ) * (2 * Real.pi)) * (1 + ‖dualDiffFreq m p‖) ^ 1 := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hrhs_nn : 0 ≤ ((m + 1 : ℝ) * (2 * Real.pi)) * (1 + ‖dualDiffFreq m p‖) ^ 1 := by positivity
  rw [pi_norm_le_iff_of_nonneg hrhs_nn]
  intro j
  rw [pi_norm_le_iff_of_nonneg hrhs_nn]
  intro μ
  rw [Real.norm_eq_abs]
  have heta : |p j μ| = |-Matrix.mulVec minkowskiEta4 (p j) μ| := by
    fin_cases μ <;>
      simp [minkowskiEta4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_four]
  rw [heta, ← dualDiffQVec_telescope m p j μ]
  calc |∑ i : Fin (m + 1), if i.1 ≤ j.1 then dualDiffQVec m p i μ else 0|
      ≤ ∑ i : Fin (m + 1), |if i.1 ≤ j.1 then dualDiffQVec m p i μ else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (m + 1), (2 * Real.pi) * ‖dualDiffFreq m p‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcoord : |dualDiffQVec m p i μ| ≤ (2 * Real.pi) * ‖dualDiffFreq m p‖ := by
          have hlp : ‖(dualDiffFreq m p).ofLp (i, μ)‖ ≤ ‖dualDiffFreq m p‖ :=
            PiLp.norm_apply_le (dualDiffFreq m p) (i, μ)
          have hval : (dualDiffFreq m p).ofLp (i, μ) = -(2 * Real.pi)⁻¹ * dualDiffQVec m p i μ := rfl
          rw [hval, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos hpi_pos] at hlp
          have hm := mul_le_mul_of_nonneg_left hlp hpi_pos.le
          field_simp [hpi_pos.ne'] at hm
          exact hm
        by_cases hij : i.1 ≤ j.1
        · simpa [hij] using hcoord
        · simp [hij]; positivity
    _ = ((m + 1 : ℝ) * (2 * Real.pi)) * ‖dualDiffFreq m p‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((m + 1 : ℝ) * (2 * Real.pi)) * (1 + ‖dualDiffFreq m p‖) ^ 1 := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Difference-coordinate Minkowski Fourier transform as a continuous linear map
    `𝓢(SpacetimeN (m + 1), ℂ) →L[ℂ] 𝓢(SpacetimeN m, ℂ)`. -/
def diffMinkowskiFourierCLM (m : ℕ) :
    SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN m) ℂ :=
  (SchwartzMap.compCLM ℂ (dualDiffFreq m).hasTemperateGrowth
    ⟨1, (m + 1 : ℝ) * (2 * Real.pi), norm_le_dualDiffFreq m⟩).comp
    ((SchwartzMap.fourierTransformCLM ℂ).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spacetimeToEuclid (m + 1)).symm))

theorem diffMinkowskiFourierCLM_apply (m : ℕ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (p : SpacetimeN m) :
    diffMinkowskiFourierCLM m F p =
      ∫ x : SpacetimeN (m + 1),
        F x * Complex.exp (Complex.I * ∑ j : Fin m,
          (minkowskiInner4 (p j) (x j.succ - x j.castSucc) : ℂ)) := by
  change 𝓕 (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spacetimeToEuclid (m + 1)).symm F))
    (dualDiffFreq m p) = _
  rw [Real.fourier_eq', integral_euclideanSpace_eq_spacetimeN (m + 1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have harg : ((-2 * Real.pi * inner ℝ (spacetimeToEuclid (m + 1) x) (dualDiffFreq m p) : ℝ) : ℂ) *
      Complex.I =
      Complex.I * ∑ j : Fin m, (minkowskiInner4 (p j) (x j.succ - x j.castSucc) : ℂ) := by
    have hreal := inner_spacetimeToEuclid_dualDiffFreq m x p
    have hcast : ((-2 * Real.pi * inner ℝ (spacetimeToEuclid (m + 1) x) (dualDiffFreq m p) : ℝ) : ℂ) =
        ∑ j : Fin m, (minkowskiInner4 (p j) (x j.succ - x j.castSucc) : ℂ) := by
      exact_mod_cast hreal
    rw [hcast, mul_comm]
  change Complex.exp (((-2 * Real.pi * inner ℝ (spacetimeToEuclid (m + 1) x) (dualDiffFreq m p) : ℝ) : ℂ) *
      Complex.I) •
      F ((spacetimeToEuclid (m + 1)).symm (spacetimeToEuclid (m + 1) x)) = _
  rw [(spacetimeToEuclid (m + 1)).symm_apply_apply, harg, smul_eq_mul, mul_comm]

lemma diffMinkowskiFourierCLM_shift (m : ℕ) (a : Spacetime4)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    diffMinkowskiFourierCLM m (schwartzShiftN (m + 1) a F) = diffMinkowskiFourierCLM m F := by
  ext p
  rw [diffMinkowskiFourierCLM_apply, diffMinkowskiFourierCLM_apply]
  let aN : SpacetimeN (m + 1) := fun _ ↦ a
  let shiftEq : SpacetimeN (m + 1) ≃ᵐ SpacetimeN (m + 1) :=
    MeasurableEquiv.addRight aN
  have hmp : MeasurePreserving shiftEq volume volume :=
    measurePreserving_add_right volume aN
  rw [← hmp.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have happ : (schwartzShiftN (m + 1) a F) (shiftEq x) = F x := by
    change F ((x + aN) - aN) = F x
    rw [add_sub_cancel_right]
  have hdiff : ∀ j : Fin m, (shiftEq x) j.succ - (shiftEq x) j.castSucc = x j.succ - x j.castSucc := by
    intro j; ext μ; simp [shiftEq, aN]
  dsimp only
  rw [happ]
  have hexp : Complex.exp (Complex.I * ∑ j : Fin m,
        (minkowskiInner4 (p j) ((shiftEq x) j.succ - (shiftEq x) j.castSucc) : ℂ)) =
      Complex.exp (Complex.I * ∑ j : Fin m,
        (minkowskiInner4 (p j) (x j.succ - x j.castSucc) : ℂ)) := by
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdiff j]
  rw [hexp]

/-- **TEMPERED CONE KERNEL (`TemperedConeKernel4D`, `P5`):**
    A `SigmaFinite` measure `μ` of temperate growth on `(ℝ^4)^m` supported on
    `(ClosedForwardCone4D)^m`. Produces a holomorphic forward-tube function `tubeFn` on
    `ForwardTubeSet m` and a translation-invariant global Minkowski `TemperedDistribution`
    boundary value `wightman` satisfying `hTube_holo` and `hTube_wightman_boundary`. -/
structure TemperedConeKernel4D (m : ℕ) where
  μ : Measure (SpacetimeN m)
  [hSigma : SigmaFinite μ]
  [hTemperate : μ.HasTemperateGrowth]
  hCone : ∀ᵐ p ∂μ, ∀ j : Fin m, p j ∈ ClosedForwardCone4D

attribute [instance] TemperedConeKernel4D.hSigma TemperedConeKernel4D.hTemperate

/-- Forward-tube Fourier–Laplace integral `∫ exp(I ∑_j p_j · ζ_j) dμ(p)`. -/
def TemperedConeKernel4D.tubeFn {m : ℕ} (K : TemperedConeKernel4D m)
    (ζ : Fin m → Fin 4 → ℂ) : ℂ :=
  ∫ p : SpacetimeN m, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ

lemma TemperedConeKernel4D.integrable_pow_exp_neg {m : ℕ} (K : TemperedConeKernel4D m)
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun p : SpacetimeN m ↦ ‖p‖ ^ k * Real.exp (-c * ∑ j : Fin m, p j 0)) K.μ := by
  let sCone : Set (SpacetimeN m) := {p | ∀ j : Fin m, p j ∈ ClosedForwardCone4D}
  let g : SpacetimeN m → ℝ :=
    sCone.indicator (fun p : SpacetimeN m ↦ Real.exp (-c * ∑ j : Fin m, p j 0))
  have hg_meas : AEStronglyMeasurable g K.μ := by
    have hset : MeasurableSet sCone := by
      have heq : sCone = ⋂ j : Fin m,
          {p : SpacetimeN m | 0 ≤ p j 0 ∧ 0 ≤ minkowskiSq4 (p j)} := by
        ext p; simp [sCone, ClosedForwardCone4D]
      rw [heq]
      refine MeasurableSet.iInter fun j : Fin m ↦ ?_
      have hc1 : Continuous (fun p : SpacetimeN m ↦ p j 0) := by fun_prop
      have hc2 : Continuous (fun p : SpacetimeN m ↦ minkowskiSq4 (p j)) :=
        continuous_minkowskiSq4.comp (continuous_apply j)
      exact ((isClosed_le continuous_const hc1).inter (isClosed_le continuous_const hc2)).measurableSet
    exact (by fun_prop : Continuous fun p : SpacetimeN m ↦
      Real.exp (-c * ∑ j : Fin m, p j 0)).aestronglyMeasurable.indicator hset
  have hg_le1 : ∀ p : SpacetimeN m, ‖g p‖ ≤ 1 := by
    intro p
    dsimp [g]
    by_cases hp : p ∈ sCone
    · rw [Set.indicator_of_mem hp, abs_of_nonneg (Real.exp_pos _).le]
      have hsum : 0 ≤ ∑ j : Fin m, p j 0 := Finset.sum_nonneg fun j _ ↦ (hp j).1
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    · rw [Set.indicator_of_notMem hp]; simp
  let M : ℕ := k + K.μ.integrablePower
  have hg_pow : ∀ p : SpacetimeN m, ‖p‖ ^ M * ‖g p‖ ≤ ((M : ℝ) / c) ^ M := by
    intro p
    dsimp [g]
    by_cases hp : p ∈ sCone
    · rw [Set.indicator_of_mem hp, abs_of_nonneg (Real.exp_pos _).le]
      have hnorm : ‖p‖ ≤ ∑ j : Fin m, p j 0 := closedForwardCone4D_norm_le_sum_zero hp
      have hsum : 0 ≤ ∑ j : Fin m, p j 0 := Finset.sum_nonneg fun j _ ↦ (hp j).1
      calc ‖p‖ ^ M * Real.exp (-c * ∑ j : Fin m, p j 0)
          ≤ (∑ j : Fin m, p j 0) ^ M * Real.exp (-c * ∑ j : Fin m, p j 0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm M) (Real.exp_pos _).le
        _ ≤ ((M : ℝ) / c) ^ M := pow_mul_exp_neg_le hc hsum M
    · rw [Set.indicator_of_notMem hp]; simp; positivity
  have hint_g := integrable_of_le_of_pow_mul_le (μ := K.μ) hg_le1 hg_pow hg_meas
  refine hint_g.congr ?_
  filter_upwards [K.hCone] with p hp
  have hp_mem : p ∈ sCone := hp
  show ‖p‖ ^ k * ‖sCone.indicator (fun q : SpacetimeN m ↦ Real.exp (-c * ∑ j : Fin m, q j 0)) p‖ = _
  rw [Set.indicator_of_mem hp_mem, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma TemperedConeKernel4D.integrable_tubeExp {m : ℕ} (K : TemperedConeKernel4D m)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    Integrable (fun p : SpacetimeN m ↦ Complex.exp (tubePhaseCLM m p ζ)) K.μ := by
  let c : ℝ := Finset.inf' (insert (1 : ℝ) (Finset.univ.image (fun j : Fin m ↦ coneGap4D (imVec4 (ζ j)))))
    (Finset.insert_nonempty 1 _) id
  have hc_pos : 0 < c := by
    dsimp [c]
    rw [Finset.lt_inf'_iff]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact one_pos
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'
      exact coneGap4D_pos (hζ j)
  have hc_le : ∀ j : Fin m, c ≤ coneGap4D (imVec4 (ζ j)) := fun j ↦
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hdom := K.integrable_pow_exp_neg hc_pos 0
  have hmeas : AEStronglyMeasurable (fun p : SpacetimeN m ↦ Complex.exp (tubePhaseCLM m p ζ)) K.μ := by
    have hcont : Continuous (fun p : SpacetimeN m ↦ Complex.exp (tubePhaseCLM m p ζ)) := by
      refine Complex.continuous_exp.comp ?_
      change Continuous (fun p : SpacetimeN m ↦ Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (ζ j))
      unfold complexMinkowskiInner4
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [K.hCone] with p hp
  rw [pow_zero, one_mul, norm_cexp_tubePhaseCLM]
  refine Real.exp_le_exp.mpr ?_
  rw [neg_mul]
  refine neg_le_neg ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc c * p j 0 ≤ coneGap4D (imVec4 (ζ j)) * p j 0 :=
        mul_le_mul_of_nonneg_right (hc_le j) (hp j).1
    _ ≤ minkowskiInner4 (p j) (imVec4 (ζ j)) := minkowskiInner4_ge_cone_gap (hp j) (hζ j)

theorem TemperedConeKernel4D.tubeFn_differentiableOn {m : ℕ} (K : TemperedConeKernel4D m) :
    DifferentiableOn ℂ K.tubeFn (ForwardTubeSet m) := by
  intro ζ₀ hζ₀
  refine DifferentiableAt.differentiableWithinAt ?_
  let c₀ : ℝ := Finset.inf' (insert (2 : ℝ) (Finset.univ.image (fun j : Fin m ↦ coneGap4D (imVec4 (ζ₀ j)))))
    (Finset.insert_nonempty 2 _) id
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    rw [Finset.lt_inf'_iff]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · norm_num
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'
      exact coneGap4D_pos (hζ₀ j)
  have hc₀_le : ∀ j : Fin m, c₀ ≤ coneGap4D (imVec4 (ζ₀ j)) := fun j ↦
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let c : ℝ := c₀ / 2
  have hc_pos : 0 < c := half_pos hc₀_pos
  let s : Set (Fin m → Fin 4 → ℂ) :=
    ForwardTubeSet m ∩ {ζ | ∀ j : Fin m, c < coneGap4D (imVec4 (ζ j))}
  have hs_open : IsOpen s := by
    have hs2 : IsOpen {ζ : Fin m → Fin 4 → ℂ | ∀ j : Fin m, c < coneGap4D (imVec4 (ζ j))} := by
      have heq : {ζ : Fin m → Fin 4 → ℂ | ∀ j : Fin m, c < coneGap4D (imVec4 (ζ j))} =
          ⋂ j : Fin m, {ζ : Fin m → Fin 4 → ℂ | c < coneGap4D (imVec4 (ζ j))} := by
        ext ζ; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun j : Fin m ↦ ?_
      have hcont : Continuous (fun ζ : Fin m → Fin 4 → ℂ ↦ coneGap4D (imVec4 (ζ j))) :=
        continuous_coneGap4D.comp (continuous_imVec4.comp (continuous_apply j))
      exact isOpen_lt continuous_const hcont
    exact (isOpen_forwardTubeSet m).inter hs2
  have hζ₀_s : ζ₀ ∈ s := ⟨hζ₀, fun j ↦ by dsimp [c]; linarith [hc₀_le j, hc₀_pos]⟩
  let F : (Fin m → Fin 4 → ℂ) → SpacetimeN m → ℂ :=
    fun ζ p ↦ Complex.exp (tubePhaseCLM m p ζ)
  let F' : (Fin m → Fin 4 → ℂ) → SpacetimeN m → ((Fin m → Fin 4 → ℂ) →L[ℂ] ℂ) :=
    fun ζ p ↦ Complex.exp (tubePhaseCLM m p ζ) • tubePhaseCLM m p
  let bound : SpacetimeN m → ℝ :=
    fun p ↦ (4 * (m : ℝ)) * (‖p‖ ^ 1 * Real.exp (-c * ∑ j : Fin m, p j 0))
  have hF_meas : ∀ᶠ ζ in 𝓝 ζ₀, AEStronglyMeasurable (F ζ) K.μ := by
    refine Filter.Eventually.of_forall fun ζ ↦ ?_
    have hcont : Continuous (F ζ) := by
      refine Complex.continuous_exp.comp ?_
      change Continuous (fun p : SpacetimeN m ↦ Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (ζ j))
      unfold complexMinkowskiInner4
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' ζ₀) K.μ := by
    have hcont_exp : Continuous (F ζ₀) := by
      refine Complex.continuous_exp.comp ?_
      change Continuous (fun p : SpacetimeN m ↦ Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (ζ₀ j))
      unfold complexMinkowskiInner4
      fun_prop
    have hcont_lin : Continuous (tubePhaseCLM m) := by
      -- Linear map between finite-dimensional real normed spaces is continuous!
      let L_real : SpacetimeN m →ₗ[ℝ] ((Fin m → Fin 4 → ℂ) →L[ℂ] ℂ) :=
        { toFun := tubePhaseCLM m
          map_add' := fun p₁ p₂ ↦ by
            ext ζ
            change Complex.I * ∑ j : Fin m, complexMinkowskiInner4 ((p₁ + p₂) j) (ζ j) =
              Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p₁ j) (ζ j) +
              Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p₂ j) (ζ j)
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            unfold complexMinkowskiInner4; simp [Pi.add_apply]; ring
          map_smul' := fun r p ↦ by
            ext ζ
            change Complex.I * ∑ j : Fin m, complexMinkowskiInner4 ((r • p) j) (ζ j) =
              (r : ℂ) * (Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (ζ j))
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            unfold complexMinkowskiInner4; simp [Pi.smul_apply]; ring }
      exact L_real.continuous_of_finiteDimensional
    exact (hcont_exp.smul hcont_lin).aestronglyMeasurable
  have h_bound : ∀ᵐ p ∂K.μ, ∀ ζ ∈ s, ‖F' ζ p‖ ≤ bound p := by
    filter_upwards [K.hCone] with p hp ζ hζ
    dsimp [F', bound]
    rw [norm_smul, norm_cexp_tubePhaseCLM]
    have hexp_le : Real.exp (-∑ j : Fin m, minkowskiInner4 (p j) (imVec4 (ζ j))) ≤
        Real.exp (-c * ∑ j : Fin m, p j 0) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul]
      refine neg_le_neg ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc c * p j 0 ≤ coneGap4D (imVec4 (ζ j)) * p j 0 :=
            mul_le_mul_of_nonneg_right (hζ.2 j).le (hp j).1
        _ ≤ minkowskiInner4 (p j) (imVec4 (ζ j)) := minkowskiInner4_ge_cone_gap (hp j) (hζ.1 j)
    have hclm := norm_tubePhaseCLM_le m p
    rw [pow_one]
    calc Real.exp (-∑ j : Fin m, minkowskiInner4 (p j) (imVec4 (ζ j))) * ‖tubePhaseCLM m p‖
        ≤ Real.exp (-c * ∑ j : Fin m, p j 0) * (4 * (m : ℝ) * ‖p‖) :=
          mul_le_mul hexp_le hclm (norm_nonneg _) (Real.exp_pos _).le
      _ = 4 * (m : ℝ) * (‖p‖ * Real.exp (-c * ∑ j : Fin m, p j 0)) := by ring
  have hbound_int : Integrable bound K.μ :=
    (K.integrable_pow_exp_neg hc_pos 1).const_mul (4 * (m : ℝ))
  have h_diff : ∀ᵐ p ∂K.μ, ∀ ζ ∈ s, HasFDerivAt (F · p) (F' ζ p) ζ := by
    refine Filter.Eventually.of_forall fun p ζ _ ↦ ?_
    exact (Complex.hasDerivAt_exp (tubePhaseCLM m p ζ)).comp_hasFDerivAt ζ
      (tubePhaseCLM m p).hasFDerivAt
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (hs_open.mem_nhds hζ₀_s)
    hF_meas (K.integrable_tubeExp hζ₀) hF'_meas h_bound hbound_int h_diff).differentiableAt

theorem TemperedConeKernel4D.tubeFn_holo {m : ℕ} (K : TemperedConeKernel4D m)
    (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ)
    (hζ₀ : ∀ j : Fin m, imVec4 (ζ₀ j) ∈ ForwardCone4D) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ K.tubeFn (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)))
      (ζ₀ j₀ μ₀) := by
  have hdiff_at := K.tubeFn_differentiableOn.differentiableAt
    ((isOpen_forwardTubeSet m).mem_nhds hζ₀)
  have hupd : DifferentiableAt ℂ
      (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)) (ζ₀ j₀ μ₀) := by
    refine differentiableAt_pi.mpr fun j ↦ differentiableAt_pi.mpr fun μ ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      by_cases hμ : μ = μ₀
      · subst hμ; simp
      · simp [hμ]
    · simp [hj]
  have hself : Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀)) = ζ₀ := by simp
  have hdiff_at' : DifferentiableAt ℂ K.tubeFn
      (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀))) :=
    hself.symm ▸ hdiff_at
  show DifferentiableAt ℂ
    (K.tubeFn ∘ fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)) (ζ₀ j₀ μ₀)
  exact DifferentiableAt.comp (ζ₀ j₀ μ₀) hdiff_at' hupd

/-- Global Minkowski Wightman tempered distribution `W_{m+1} ∈ 𝓢'((ℝ^4)^{m+1}, ℂ)` of `K`. -/
def TemperedConeKernel4D.wightman {m : ℕ} (K : TemperedConeKernel4D m) :
    TemperedDistribution (SpacetimeN (m + 1)) ℂ :=
  PointwiseConvergenceCLM.precomp ℂ (diffMinkowskiFourierCLM m) K.μ.toTemperedDistribution

@[simp]
lemma TemperedConeKernel4D.wightman_apply {m : ℕ} (K : TemperedConeKernel4D m)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    K.wightman F = ∫ p : SpacetimeN m, diffMinkowskiFourierCLM m F p ∂K.μ := rfl

theorem TemperedConeKernel4D.wightman_shift {m : ℕ} (K : TemperedConeKernel4D m)
    (a : Spacetime4) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    K.wightman (schwartzShiftN (m + 1) a F) = K.wightman F := by
  simp only [wightman_apply, diffMinkowskiFourierCLM_shift]

/-- **TEMPERED FORWARD-TUBE BOUNDARY CONVERGENCE (`TemperedConeKernel4D.tube_wightman_boundary`, `P5`):**
    Along EVERY direction `η ∈ ForwardCone4D`, the forward-tube integral converges as `ε → 0⁺`
    to `K.wightman F`. -/
theorem TemperedConeKernel4D.tube_wightman_boundary {m : ℕ} (K : TemperedConeKernel4D m)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * K.tubeFn (minkowskiTubeDiff m η ε x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (K.wightman F)) := by
  -- Step 1: Swap `(x, p)` integrals for every `ε > 0` using Fubini on `volume.prod K.μ`.
  have hswap : ∀ {ε : ℝ}, 0 < ε →
      (∫ x : SpacetimeN (m + 1), F x * K.tubeFn (minkowskiTubeDiff m η ε x)) =
        ∫ p : SpacetimeN m, diffMinkowskiFourierCLM m F p *
          Complex.exp (-((ε : ℂ) * ∑ j : Fin m, (minkowskiInner4 (p j) η : ℂ))) ∂K.μ := by
    intro ε hε
    have hphase_split : ∀ (x : SpacetimeN (m + 1)) (p : SpacetimeN m),
        Complex.exp (tubePhaseCLM m p (minkowskiTubeDiff m η ε x)) =
          Complex.exp (Complex.I * ∑ j : Fin m,
            (minkowskiInner4 (p j) (x j.succ - x j.castSucc) : ℂ)) *
          Complex.exp (-((ε : ℂ) * ∑ j : Fin m, (minkowskiInner4 (p j) η : ℂ))) := by
      intro x p
      rw [← Complex.exp_add]
      congr 1
      change Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (minkowskiTubeDiff m η ε x j) = _
      have hterm : ∀ j : Fin m,
          complexMinkowskiInner4 (p j) (minkowskiTubeDiff m η ε x j) =
            (minkowskiInner4 (p j) (x j.succ - x j.castSucc) : ℂ) +
              Complex.I * (ε : ℂ) * (minkowskiInner4 (p j) η : ℂ) := by
        intro j
        unfold complexMinkowskiInner4 minkowskiTubeDiff minkowskiInner4
        simp only [Pi.sub_apply]
        push_cast
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (ε : ℂ) * (∑ j : Fin m, (minkowskiInner4 (p j) η : ℂ)) * hI2
    let c : ℝ := ε * coneGap4D η
    have hc_pos : 0 < c := mul_pos hε (coneGap4D_pos hη)
    have hp_int : Integrable (fun p : SpacetimeN m ↦ Real.exp (-c * ∑ j : Fin m, p j 0)) K.μ := by
      simpa using K.integrable_pow_exp_neg hc_pos 0
    let H : SpacetimeN (m + 1) × SpacetimeN m → ℂ :=
      fun q ↦ F q.1 * Complex.exp (tubePhaseCLM m q.2 (minkowskiTubeDiff m η ε q.1))
    have hH_meas : AEStronglyMeasurable H (volume.prod K.μ) := by
      have hcont : Continuous H := by
        refine (F.continuous.comp continuous_fst).mul (Complex.continuous_exp.comp ?_)
        change Continuous (fun q : SpacetimeN (m + 1) × SpacetimeN m ↦
          Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (q.2 j) (minkowskiTubeDiff m η ε q.1 j))
        unfold complexMinkowskiInner4 minkowskiTubeDiff
        fun_prop
      exact hcont.aestronglyMeasurable
    have hdom_prod : Integrable
        (fun q : SpacetimeN (m + 1) × SpacetimeN m ↦
          ‖F q.1‖ * Real.exp (-c * ∑ j : Fin m, q.2 j 0)) (volume.prod K.μ) :=
      (F.integrable (μ := volume)).norm.mul_prod hp_int
    have hH_int : Integrable H (volume.prod K.μ) := by
      refine hdom_prod.mono' hH_meas ?_
      have hae : ∀ᵐ q : SpacetimeN (m + 1) × SpacetimeN m ∂(volume.prod K.μ),
          ∀ j : Fin m, q.2 j ∈ ClosedForwardCone4D :=
        Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually K.hCone
      filter_upwards [hae] with q hq
      dsimp [H]
      rw [norm_mul, norm_cexp_tubePhaseCLM]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul]
      refine neg_le_neg ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have him_eq : imVec4 (minkowskiTubeDiff m η ε q.1 j) = ε • η := by
        ext μ; simp [imVec4, minkowskiTubeDiff]
      have hlin : minkowskiInner4 (q.2 j) (ε • η) = ε * minkowskiInner4 (q.2 j) η := by
        unfold minkowskiInner4; simp; ring
      rw [him_eq, hlin]
      dsimp [c]
      calc (ε * coneGap4D η) * q.2 j 0 = ε * (coneGap4D η * q.2 j 0) := by ring
        _ ≤ ε * minkowskiInner4 (q.2 j) η :=
            mul_le_mul_of_nonneg_left (minkowskiInner4_ge_cone_gap (hq j) hη) hε.le
    have h1 : (∫ x : SpacetimeN (m + 1), F x * K.tubeFn (minkowskiTubeDiff m η ε x)) =
        ∫ x : SpacetimeN (m + 1), ∫ p : SpacetimeN m, H (x, p) ∂K.μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [H, TemperedConeKernel4D.tubeFn]
      rw [integral_const_mul]
    rw [h1, MeasureTheory.integral_integral_swap hH_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have h2 : (∫ x : SpacetimeN (m + 1), H (x, p)) =
        ∫ x : SpacetimeN (m + 1),
          (F x * Complex.exp (Complex.I * ∑ j : Fin m,
            (minkowskiInner4 (p j) (x j.succ - x j.castSucc) : ℂ))) *
          Complex.exp (-((ε : ℂ) * ∑ j : Fin m, (minkowskiInner4 (p j) η : ℂ))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [H]
      rw [hphase_split x p, mul_assoc]
    dsimp only
    rw [h2, integral_mul_const, diffMinkowskiFourierCLM_apply]
  -- Step 2: Apply Dominated Convergence in `p` as `ε → 0⁺`.
  rw [K.wightman_apply]
  refine Filter.Tendsto.congr' ?_
    (tendsto_integral_filter_of_dominated_convergence
      (F := fun (ε : ℝ) (p : SpacetimeN m) ↦ diffMinkowskiFourierCLM m F p *
        Complex.exp (-((ε : ℂ) * ∑ j : Fin m, (minkowskiInner4 (p j) η : ℂ))))
      (f := fun p : SpacetimeN m ↦ diffMinkowskiFourierCLM m F p)
      (fun p : SpacetimeN m ↦ ‖diffMinkowskiFourierCLM m F p‖) ?_ ?_ ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hswap hε).symm
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    refine (diffMinkowskiFourierCLM m F).continuous.aestronglyMeasurable.mul ?_
    have hcont : Continuous (fun p : SpacetimeN m ↦
        Complex.exp (-((ε : ℂ) * ∑ j : Fin m, (minkowskiInner4 (p j) η : ℂ)))) := by
      unfold minkowskiInner4
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [K.hCone] with p hp
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((ε : ℂ) * ∑ j : Fin m, (minkowskiInner4 (p j) η : ℂ))).re ≤ 0 := by
      have hcast : (-((ε : ℂ) * ∑ j : Fin m, (minkowskiInner4 (p j) η : ℂ))).re =
          -(ε * ∑ j : Fin m, minkowskiInner4 (p j) η) := by
        simp [Complex.mul_re]
      rw [hcast]
      have hsum_nn : 0 ≤ ∑ j : Fin m, minkowskiInner4 (p j) η := by
        refine Finset.sum_nonneg fun j _ ↦ ?_
        exact (mul_nonneg (coneGap4D_pos hη).le (hp j).1).trans
          (minkowskiInner4_ge_cone_gap (hp j) hη)
      linarith [mul_nonneg hε.out.le hsum_nn]
    calc ‖diffMinkowskiFourierCLM m F p‖ *
          Real.exp (-((ε : ℂ) * ∑ j : Fin m, (minkowskiInner4 (p j) η : ℂ))).re
        ≤ ‖diffMinkowskiFourierCLM m F p‖ * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hre) (norm_nonneg _)
      _ = ‖diffMinkowskiFourierCLM m F p‖ := mul_one _
  · exact (diffMinkowskiFourierCLM m F).integrable (μ := K.μ) |>.norm
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    have hc : Continuous (fun ε : ℝ ↦ diffMinkowskiFourierCLM m F p *
        Complex.exp (-((ε : ℂ) * ∑ j : Fin m, (minkowskiInner4 (p j) η : ℂ)))) := by
      fun_prop
    have htend := hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using htend

/-- **BOUNDARY LORENTZ INVARIANCE TRANSFER (`wightman_lorentz_of_tube_lorentz`, `P5`):**
    For any `m : ℕ`, if `tubeFn` is `ProperOrthochronousLorentz4`-invariant on `ForwardTubeSet m`
    and `wightman` is its boundary value along every `η ∈ ForwardCone4D`, then `wightman` is
    `ProperOrthochronousLorentz4`-invariant on all `F : SchwartzMap (SpacetimeN (m + 1)) ℂ`. -/
theorem wightman_lorentz_of_tube_lorentz {m : ℕ}
    {T : (Fin m → Fin 4 → ℂ) → ℂ}
    {W : TemperedDistribution (SpacetimeN (m + 1)) ℂ}
    (hT_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) {ζ : Fin m → Fin 4 → ℂ},
      ζ ∈ ForwardTubeSet m → T (lorentzTubeAct m Λ ζ) = T ζ)
    (hBoundary : ∀ (η : Spacetime4), η ∈ ForwardCone4D →
      ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
        Filter.Tendsto
          (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (minkowskiTubeDiff m η ε x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (W F)))
    (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    W (schwartzLorentzN (m + 1) Λ F) = W F := by
  let η₀ : Spacetime4 := ![1, 0, 0, 0]
  have hη₀ : η₀ ∈ ForwardCone4D := by
    refine ⟨by simp [η₀], ?_⟩
    simp [η₀, minkowskiSq4]
  let η' : Spacetime4 := Matrix.mulVec Λ.mat η₀
  have hη' : η' ∈ ForwardCone4D := mem_forwardCone4D_mulVec Λ hη₀
  have hL := hBoundary η₀ hη₀ (schwartzLorentzN (m + 1) Λ F)
  have hR := hBoundary η' hη' F
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hmp := Aperanton.ClaySpecTrivialCore4D.measurePreserving_lorentzEquivN (m + 1) Λ
  rw [← MeasurePreserving.integral_comp'
    (f := (lorentzEquivN (m + 1) Λ).toHomeomorph.toMeasurableEquiv) hmp
    (fun y : SpacetimeN (m + 1) ↦ F y * T (minkowskiTubeDiff m η' ε y))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change F (lorentzEquivN (m + 1) Λ x) * T (minkowskiTubeDiff m η' ε (lorentzEquivN (m + 1) Λ x)) =
    F (lorentzEquivN (m + 1) Λ x) * T (minkowskiTubeDiff m η₀ ε x)
  congr 1
  have hmem : minkowskiTubeDiff m η₀ ε x ∈ ForwardTubeSet m :=
    fun j ↦ imVec4_minkowskiTubeDiff hη₀ hε x j
  have hact : lorentzTubeAct m Λ (minkowskiTubeDiff m η₀ ε x) =
      minkowskiTubeDiff m η' ε (lorentzEquivN (m + 1) Λ x) := by
    ext j μ
    dsimp [lorentzTubeAct, minkowskiTubeDiff, η']
    change (∑ ν : Fin 4, (Λ.mat μ ν : ℂ) *
        (((x j.succ ν - x j.castSucc ν : ℝ) : ℂ) + Complex.I * ((ε * η₀ ν : ℝ) : ℂ))) =
      (((Matrix.mulVec Λ.mat (x j.succ) μ - Matrix.mulVec Λ.mat (x j.castSucc) μ : ℝ) : ℂ) +
        Complex.I * ((ε * (Matrix.mulVec Λ.mat η₀) μ : ℝ) : ℂ))
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    push_cast
    ring
  rw [← hact]
  exact hT_lorentz Λ hmem

/-- **SPACELIKE LOCALITY REDUCTION TO `(0, 1)` SPATIAL AXIS (`wightman_locality_of_lorentz_and_equalTime_axis1`, `P5`):**
    If `W : TemperedDistribution (SpacetimeN n) ℂ` is `ProperOrthochronousLorentz4`-invariant,
    then for every adjacent index pair `(i, i + 1)` and every spacelike configuration `x₀`
    (`minkowskiSq4 (x₀ i - x₀ ⟨i.1 + 1, hi⟩) < 0`), there exists `Λ : ProperOrthochronousLorentz4`
    mapping `x₀` to an equal-time spatial-axis-1 configuration `y₀ = lorentzEquivN n Λ x₀` with
    `y₀ i - y₀ ⟨i.1 + 1, hi⟩ = ![0, r, 0, 0]` (`0 < r`), and `W` swaps `(i, i + 1)` on `F` if and
    only if `W` swaps `(i, i + 1)` on `schwartzLorentzN n Λ⁻¹ F`. Consequently, swap symmetry on
    any Lorentz-invariant class deduced at equal-time spatial-axis-1 configurations implies full
    spacelike locality `hWightman_locality`. -/
theorem wightman_locality_of_lorentz_and_equalTime_axis1 {n : ℕ}
    (W : TemperedDistribution (SpacetimeN n) ℂ)
    (hW_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) (G : SchwartzMap (SpacetimeN n) ℂ),
      W (schwartzLorentzN n Λ G) = W G)
    (i : Fin n) (hi : i.1 + 1 < n)
    (P : SchwartzMap (SpacetimeN n) ℂ → Prop)
    (hP_spacelike : ∀ F : SchwartzMap (SpacetimeN n) ℂ,
      (∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) → P F)
    (hP_symm : ∀ G : SchwartzMap (SpacetimeN n) ℂ, P G →
      (∀ y₀ : SpacetimeN n, G y₀ ≠ 0 →
        ∃ (Λ : ProperOrthochronousLorentz4) (r : ℝ), 0 < r ∧
          (lorentzEquivN n Λ y₀) i - (lorentzEquivN n Λ y₀) ⟨i.1 + 1, hi⟩ = ![0, r, 0, 0]) →
      W (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) G) = W G)
    (F : SchwartzMap (SpacetimeN n) ℂ)
    (hF : ∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) :
    W (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) = W F := by
  refine hP_symm F (hP_spacelike F hF) fun x₀ hx₀ ↦ ?_
  have hsp := hF x₀ hx₀
  obtain ⟨Λ, hΛ⟩ := spacelike_eq_lorentz_spatial_axis1 hsp
  refine ⟨Λ, Real.sqrt (-minkowskiSq4 (x₀ i - x₀ ⟨i.1 + 1, hi⟩)),
    Real.sqrt_pos.mpr (neg_pos.mpr hsp), ?_⟩
  change Matrix.mulVec Λ.mat (x₀ i) - Matrix.mulVec Λ.mat (x₀ ⟨i.1 + 1, hi⟩) = _
  rw [← Matrix.mulVec_sub]
  exact hΛ

/-! ## Part 3B. Bargmann–Hall–Wightman 2-Point Spacelike Locality & Two-Sided Källén–Lehmann Control (`P5`–`P6`) -/

/-- Complexified `(0, 1)` boost preservation of `ForwardTubeSet 1` on the Bargmann–Hall–Wightman
    `[0, π / 2]` strip around `ζ = fun _ ↦ ![i a, r + i b, 0, 0]` (`0 < r`, `|b| < a`). -/
lemma imVec4_complexBoost01Act_bhw {z : ℂ} {a b r : ℝ}
    (hstrip : |b * Real.cos z.im| < a * Real.cos z.im + r * Real.sin z.im) :
    imVec4 (complexBoost01Act 1 z
      (fun _ ↦ ![(Complex.I * (a : ℂ)), (r : ℂ) + Complex.I * (b : ℂ), 0, 0]) 0) ∈
      ForwardCone4D := by
  let u : ℝ := z.re
  let θ : ℝ := z.im
  let A : ℝ := a * Real.cos θ + r * Real.sin θ
  let B : ℝ := b * Real.cos θ
  have hz : z = (u : ℂ) + (θ : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hcosh : Complex.cosh z =
      (Real.cosh u * Real.cos θ : ℂ) + Complex.I * (Real.sinh u * Real.sin θ : ℂ) := by
    rw [hz, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hsinh : Complex.sinh z =
      (Real.sinh u * Real.cos θ : ℂ) + Complex.I * (Real.cosh u * Real.sin θ : ℂ) := by
    rw [hz, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  let w := imVec4 (complexBoost01Act 1 z
    (fun _ ↦ ![(Complex.I * (a : ℂ)), (r : ℂ) + Complex.I * (b : ℂ), 0, 0]) 0)
  have hw0 : w 0 = A * Real.cosh u + B * Real.sinh u := by
    dsimp [w, imVec4, complexBoost01Act, A, B]
    rw [hcosh, hsinh]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  have hw1 : w 1 = A * Real.sinh u + B * Real.cosh u := by
    dsimp [w, imVec4, complexBoost01Act, A, B]
    rw [hcosh, hsinh]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  have hw2 : w 2 = 0 := by simp [w, imVec4, complexBoost01Act]
  have hw3 : w 3 = 0 := by simp [w, imVec4, complexBoost01Act]
  have hAB : |B| < A := hstrip
  have hA_pos : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hsinh_abs : |Real.sinh u| < Real.cosh u := by
    have hid := Real.cosh_sq_sub_sinh_sq u
    have hsq : (Real.sinh u) ^ 2 < (Real.cosh u) ^ 2 := by linarith
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_pos hcosh_pos] at habs
  refine ⟨?_, ?_⟩
  · change 0 < w 0
    rw [hw0]
    have hb_le : -(B * Real.sinh u) ≤ |B| * Real.cosh u := by
      calc -(B * Real.sinh u) ≤ |B * Real.sinh u| := neg_le_abs _
        _ = |B| * |Real.sinh u| := abs_mul B (Real.sinh u)
        _ ≤ |B| * Real.cosh u := mul_le_mul_of_nonneg_left hsinh_abs.le (abs_nonneg B)
    have hlt : |B| * Real.cosh u < A * Real.cosh u :=
      mul_lt_mul_of_pos_right hAB hcosh_pos
    linarith
  · change 0 < minkowskiSq4 w
    unfold minkowskiSq4
    rw [hw0, hw1, hw2, hw3]
    have hid := Real.cosh_sq_sub_sinh_sq u
    have hsq : B ^ 2 < A ^ 2 := by
      nlinarith [abs_lt.mp hAB, le_abs_self B, neg_le_abs B]
    have heq : (A * Real.cosh u + B * Real.sinh u) ^ 2 -
        (A * Real.sinh u + B * Real.cosh u) ^ 2 - 0 ^ 2 - 0 ^ 2 =
        (A ^ 2 - B ^ 2) * ((Real.cosh u) ^ 2 - (Real.sinh u) ^ 2) := by ring
    rw [heq, hid, mul_one]
    linarith

/-- Explicit strip inequality `|b cos θ| < a cos θ + r sin θ` for `θ ∈ (-δ₀, π/2 + δ₀)` whenever
    `0 < r` and `|b| < a`. -/
lemma bhw_strip_ineq {a b r : ℝ} (hr : 0 < r) (hab : |b| < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ θ : ℝ, -δ₀ < θ → θ < Real.pi / 2 + δ₀ →
      |b * Real.cos θ| < a * Real.cos θ + r * Real.sin θ := by
  have ha_pos : 0 < a := lt_of_le_of_lt (abs_nonneg b) hab
  let m₀ : ℝ := min (a - |b|) r
  have hm₀_pos : 0 < m₀ := lt_min (sub_pos.mpr hab) hr
  let M₀ : ℝ := a + |b| + r
  have hM₀_pos : 0 < M₀ := by positivity
  let δ₀ : ℝ := min (Real.pi / 6) (m₀ / (4 * M₀))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  refine ⟨δ₀, hδ₀_pos, fun θ hlo hhi ↦ ?_⟩
  have hm_ab : m₀ ≤ a - |b| := min_le_left _ _
  have hm_r : m₀ ≤ r := min_le_right _ _
  have hδ_pi : δ₀ ≤ Real.pi / 6 := min_le_left _ _
  have hδ_m : δ₀ ≤ m₀ / (4 * M₀) := min_le_right _ _
  by_cases h0 : θ < 0
  · have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
      rw [← Real.cos_neg]
      have hneg_le : -θ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
      have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
      rw [← hcos_pi3]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hneg_le
    have hcos_pos : 0 < Real.cos θ := by linarith
    rw [abs_mul, abs_of_pos hcos_pos]
    have hsin_gt : -(m₀ / (4 * M₀)) < Real.sin θ := by
      have h1 : Real.sin (-θ) ≤ -θ := Real.sin_le (by linarith)
      rw [Real.sin_neg] at h1
      linarith
    have hr_sin : -(r * (m₀ / (4 * M₀))) < r * Real.sin θ := by
      have := mul_lt_mul_of_pos_left hsin_gt hr
      linarith
    have hr_le_M : r ≤ M₀ := by dsimp [M₀]; linarith [abs_nonneg b]
    have hfrac : r * (m₀ / (4 * M₀)) ≤ m₀ / 4 := by
      have h1 : r * (m₀ / (4 * M₀)) ≤ M₀ * (m₀ / (4 * M₀)) :=
        mul_le_mul_of_nonneg_right hr_le_M (by positivity)
      have h2 : M₀ * (m₀ / (4 * M₀)) = m₀ / 4 := by field_simp [hM₀_pos.ne']
      linarith
    have hmain : (a - |b|) * Real.cos θ ≥ m₀ * (1 / 2) :=
      mul_le_mul hm_ab hcos_ge (by norm_num) (sub_pos.mpr hab).le
    nlinarith
  · replace h0 : 0 ≤ θ := not_lt.mp h0
    by_cases hpi2 : θ ≤ Real.pi / 2
    · have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi2⟩
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith [Real.pi_pos]⟩
      rw [abs_mul, abs_of_nonneg hcos_nn]
      have hsum_ge1 : 1 ≤ Real.cos θ + Real.sin θ := by
        have hsq := Real.cos_sq_add_sin_sq θ
        nlinarith [mul_nonneg hcos_nn hsin_nn]
      have h1 : m₀ * (Real.cos θ + Real.sin θ) ≤ (a - |b|) * Real.cos θ + r * Real.sin θ := by
        nlinarith
      nlinarith
    · replace hpi2 : Real.pi / 2 < θ := not_le.mp hpi2
      let φ : ℝ := θ - Real.pi / 2
      have hφ_pos : 0 < φ := by dsimp [φ]; linarith
      have hφ_lt : φ < δ₀ := by dsimp [φ]; linarith
      have hsin_eq : Real.sin θ = Real.cos φ := by
        have h : θ = φ + Real.pi / 2 := by dsimp [φ]; ring
        rw [h, Real.sin_add_pi_div_two]
      have hcos_eq : Real.cos θ = -Real.sin φ := by
        have h : θ = φ + Real.pi / 2 := by dsimp [φ]; ring
        rw [h, Real.cos_add_pi_div_two]
      have hcosφ_ge : (1 / 2 : ℝ) ≤ Real.cos φ := by
        have hle : φ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hφ_pos.le (by linarith [Real.pi_pos]) hle
      have hsinφ_nn : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_mem_Icc ⟨hφ_pos.le, by linarith [Real.pi_pos]⟩
      have hsinφ_lt : Real.sin φ < m₀ / (4 * M₀) :=
        lt_of_le_of_lt (Real.sin_le hφ_pos.le) (lt_of_lt_of_le hφ_lt hδ_m)
      rw [hsin_eq, hcos_eq, mul_neg, abs_neg, abs_mul, abs_of_nonneg hsinφ_nn]
      have hab_le_M : a + |b| ≤ M₀ := by dsimp [M₀]; linarith
      have hprod_lt : (a + |b|) * Real.sin φ < m₀ / 4 := by
        have h1 : (a + |b|) * Real.sin φ < M₀ * (m₀ / (4 * M₀)) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab_le_M hsinφ_nn)
            (mul_lt_mul_of_pos_left hsinφ_lt hM₀_pos)
        have h2 : M₀ * (m₀ / (4 * M₀)) = m₀ / 4 := by field_simp [hM₀_pos.ne']
        linarith
      have hr_ge : m₀ * (1 / 2) ≤ r * Real.cos φ :=
        mul_le_mul hm_r hcosφ_ge (by norm_num) hr.le
      linarith

/-- **BARGMANN–HALL–WIGHTMAN `i π / 2` STRIP IDENTITY (`tubeFn1_spacelike_bhw`, `P5`):**
    For any holomorphic `SO⁺(1, 3)`-invariant 2-point tube function `T` on `ForwardTubeSet 1`,
    every spacelike vector `v : Spacetime4` (`minkowskiSq4 v < 0`, `r = √(-minkowskiSq4 v)`),
    and every `ε > 0`, `T (v + i ε η₀)` equals `T (fun _ ↦ ![-b + i r, -a, 0, 0])` where
    `a = ε s / r` and `b = -ε v₀ / r` (`s = √(v₁² + v₂² + v₃²)`). -/
theorem tubeFn1_spacelike_bhw
    {T : (Fin 1 → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet 1))
    (hT_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) {ζ : Fin 1 → Fin 4 → ℂ},
      ζ ∈ ForwardTubeSet 1 → T (lorentzTubeAct 1 Λ ζ) = T ζ)
    {v : Spacetime4} (hv : minkowskiSq4 v < 0) {ε : ℝ} (hε : 0 < ε) :
    let r : ℝ := Real.sqrt (-minkowskiSq4 v)
    let s : ℝ := Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
    let a : ℝ := ε * (s / r)
    let b : ℝ := -(ε * (v 0 / r))
    T (fun _ μ ↦ (v μ : ℂ) + Complex.I * ((ε * (![1, 0, 0, 0] : Spacetime4) μ : ℝ) : ℂ)) =
      T (fun _ ↦ ![(-b : ℂ) + Complex.I * (r : ℂ), (-a : ℂ), 0, 0]) := by
  intro r s a b
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hv)
  have hr_sq : r ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 - (v 0) ^ 2 := by
    have h1 : r ^ 2 = -minkowskiSq4 v := Real.sq_sqrt (neg_pos.mpr hv).le
    unfold minkowskiSq4 at h1
    linarith
  have hs_sq : s ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := by
    have h : 0 < s ^ 2 := by nlinarith [sq_nonneg (v 0), sq_pos_of_pos hr_pos]
    exact Real.sqrt_pos.mpr (by linarith [hs_sq])
  obtain ⟨R, hR⟩ := so3AlignAxis0 ![v 1, v 2, v 3]
  let χ : ℝ := -Real.arsinh (v 0 / r)
  have hsinh : Real.sinh χ = -(v 0 / r) := by simp [χ, Real.sinh_neg, Real.sinh_arsinh]
  have hcosh : Real.cosh χ = s / r := by
    have hid := Real.cosh_sq_sub_sinh_sq χ
    rw [hsinh] at hid
    have hc_sq : (Real.cosh χ) ^ 2 = (s / r) ^ 2 := by
      have hdiv : (s / r) ^ 2 - (-(v 0 / r)) ^ 2 = 1 := by
        field_simp [hr_pos.ne']
        linarith [hr_sq, hs_sq]
      linarith
    have hc_pos : 0 ≤ Real.cosh χ := (Real.cosh_pos χ).le
    have hsr_pos : 0 ≤ s / r := div_nonneg hs_pos.le hr_pos.le
    nlinarith [sq_nonneg (Real.cosh χ - s / r)]
  let Λ : ProperOrthochronousLorentz4 := boost01 χ * blockSO3Lorentz R
  let ζ₀ : Fin 1 → Fin 4 → ℂ :=
    fun _ μ ↦ (v μ : ℂ) + Complex.I * ((ε * (![1, 0, 0, 0] : Spacetime4) μ : ℝ) : ℂ)
  have hζ₀_mem : ζ₀ ∈ ForwardTubeSet 1 := by
    intro j
    have heq : imVec4 (ζ₀ j) = ε • (![1, 0, 0, 0] : Spacetime4) := by
      ext μ; simp [ζ₀, imVec4]
    rw [heq]
    refine ⟨by simp [hε], ?_⟩
    simp [minkowskiSq4]
    positivity
  let ζ₁ : Fin 1 → Fin 4 → ℂ :=
    fun _ ↦ ![(Complex.I * (a : ℂ)), (r : ℂ) + Complex.I * (b : ℂ), 0, 0]
  have hΛ_act : lorentzTubeAct 1 Λ ζ₀ = ζ₁ := by
    have hR_v : Matrix.mulVec (blockSO3Lorentz R).mat v = ![v 0, s, 0, 0] := by
      ext μ
      cases μ using Fin.cases with
      | zero =>
        simp [blockSO3Lorentz, blockSO3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      | succ i =>
        have hi := congrFun hR i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
        have hrow : Matrix.mulVec (blockSO3Lorentz R).mat v i.succ =
            R.1 i 0 * v 1 + R.1 i 1 * v 2 + R.1 i 2 * v 3 := by
          simp [blockSO3Lorentz, blockSO3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          fin_cases i <;> rfl
        rw [hrow]
        fin_cases i <;> simpa [s] using hi
    have hΛ_v : Matrix.mulVec Λ.mat v = ![0, r, 0, 0] := by
      have hmul : Λ.mat = (boost01 χ).mat * (blockSO3Lorentz R).mat := rfl
      rw [hmul, ← Matrix.mulVec_mulVec, hR_v]
      ext μ
      fin_cases μ
      · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hcosh, hsinh]
        field_simp [hr_pos.ne']; ring
      · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hcosh, hsinh]
        field_simp [hr_pos.ne']
        linarith [hr_sq, hs_sq]
      · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hΛ_η : Matrix.mulVec Λ.mat (![1, 0, 0, 0] : Spacetime4) = ![s / r, -(v 0 / r), 0, 0] := by
      have hR_η : Matrix.mulVec (blockSO3Lorentz R).mat (![1, 0, 0, 0] : Spacetime4) =
          ![1, 0, 0, 0] := by
        ext μ
        cases μ using Fin.cases with
        | zero =>
          dsimp [blockSO3Lorentz]
          rw [blockSO3Mat_mulVec_zero]
          rfl
        | succ i =>
          dsimp [blockSO3Lorentz]
          rw [blockSO3Mat_mulVec_succ]
          have hz : (fun j : Fin 3 ↦ (![1, 0, 0, 0] : Spacetime4) j.succ) = 0 := by
            ext j; fin_cases j <;> rfl
          rw [hz, Matrix.mulVec_zero]
          fin_cases i <;> rfl
      have hmul : Λ.mat = (boost01 χ).mat * (blockSO3Lorentz R).mat := rfl
      rw [hmul, ← Matrix.mulVec_mulVec, hR_η]
      ext μ
      fin_cases μ <;>
        simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hcosh, hsinh]
    ext j μ
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hsplit : lorentzTubeAct 1 Λ ζ₀ 0 μ =
        ((Matrix.mulVec Λ.mat v μ : ℝ) : ℂ) +
        Complex.I * ((ε * Matrix.mulVec Λ.mat (![1, 0, 0, 0] : Spacetime4) μ : ℝ) : ℂ) := by
      dsimp [lorentzTubeAct, ζ₀]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      push_cast
      ring
    rw [hsplit, hΛ_v, hΛ_η]
    fin_cases μ <;> simp [ζ₁, a, b]
  have hstep1 : T ζ₀ = T ζ₁ := by
    rw [← hT_lorentz Λ hζ₀_mem, hΛ_act]
  rw [hstep1]
  have hab : |b| < a := by
    have hab_sq : a ^ 2 - b ^ 2 = ε ^ 2 := by
      dsimp [a, b]
      field_simp [hr_pos.ne']
      nlinarith [hr_sq, hs_sq]
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hlt_sq : b ^ 2 < a ^ 2 := by nlinarith [sq_pos_of_pos hε]
    have habs := sq_lt_sq.mp hlt_sq
    rwa [abs_of_pos ha_pos] at habs
  obtain ⟨δ₀, hδ₀_pos, hstrip_ineq⟩ := bhw_strip_ineq hr_pos hab
  let S : Set ℂ := {z : ℂ | -δ₀ < z.im ∧ z.im < Real.pi / 2 + δ₀}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hS_conv : Convex ℝ S :=
    (convex_Ioo (-δ₀) (Real.pi / 2 + δ₀)).linear_preimage Complex.imCLM.toLinearMap
  have hmem_S : ∀ z ∈ S, complexBoost01Act 1 z ζ₁ ∈ ForwardTubeSet 1 := by
    intro z hz j
    fin_cases j
    exact imVec4_complexBoost01Act_bhw (hstrip_ineq z.im hz.1 hz.2)
  let f_strip : ℂ → ℂ := fun z ↦ T (complexBoost01Act 1 z ζ₁) - T ζ₁
  have hf_strip : DifferentiableOn ℂ f_strip S :=
    (hT_holo.comp (differentiable_complexBoost01Act 1 ζ₁).differentiableOn hmem_S).sub
      (differentiableOn_const _)
  let z_seq : ℕ → ℂ := fun k ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hz_tend : Tendsto z_seq atTop (𝓝 (0 : ℂ)) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    refine h2.congr fun k ↦ ?_
    simp [z_seq, one_div]
  have hz_ne : ∀ k : ℕ, z_seq k ≠ 0 := by
    intro k h0
    have hre := congrArg Complex.re h0
    simp only [z_seq, Complex.ofReal_re, Complex.zero_re] at hre
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hζ₁_mem : ζ₁ ∈ ForwardTubeSet 1 :=
    hΛ_act ▸ lorentzTubeAct_mem_forwardTubeSet 1 Λ hζ₀_mem
  have hz_zero : ∀ k : ℕ, f_strip (z_seq k) = 0 := by
    intro k
    dsimp [f_strip, z_seq]
    rw [complexBoost01Act_ofReal, hT_lorentz (boost01 (((k : ℝ) + 1)⁻¹)) hζ₁_mem, sub_self]
  have hz0_S : (0 : ℂ) ∈ S := by
    refine ⟨by simp [hδ₀_pos], ?_⟩
    simp
    linarith [Real.pi_pos, hδ₀_pos]
  have hw_S : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) ∈ S := by
    have him : (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)).im = Real.pi / 2 := by simp
    refine ⟨?_, ?_⟩ <;> rw [him] <;> linarith [Real.pi_pos, hδ₀_pos]
  have hval := eqOn_zero_of_differentiableOn_convex hS_open hS_conv hf_strip
    hz0_S hz_tend hz_ne hz_zero (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) hw_S
  dsimp [f_strip] at hval
  have heq_T : T ζ₁ = T (complexBoost01Act 1 (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) ζ₁) :=
    (sub_eq_zero.mp hval).symm
  rw [heq_T]
  congr 1
  have hcI : Complex.cosh (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = 0 := by
    rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsI : Complex.sinh (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two,
      Complex.ofReal_one, one_mul]
  ext j μ
  have hj0 : j = 0 := Subsingleton.elim j 0
  subst hj0
  fin_cases μ
  · simp only [Fin.zero_eta, Fin.isValue, (by decide : (0 : Fin 4) = 0), ↓reduceIte,
      complexBoost01Act, hcI, hsI, ζ₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, zero_add]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (b : ℂ) * hI2
  · simp only [Fin.mk_one, Fin.isValue, (by decide : (1 : Fin 4) ≠ 0), (by decide : (1 : Fin 4) = 1),
      ↓reduceIte, complexBoost01Act, hcI, hsI, ζ₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, zero_add]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (a : ℂ) * hI2
  · simp [complexBoost01Act, ζ₁]
  · simp [complexBoost01Act, ζ₁]

/-- Unit time-direction perturbation `e₁₀ : SpacetimeN 2` in slot `(1, 0)`. -/
private def timeSlot1Vec : SpacetimeN 2 :=
  fun k μ ↦ if k = 1 ∧ μ = 0 then 1 else 0

private lemma norm_timeSlot1Vec_le : ‖timeSlot1Vec‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro μ
  dsimp [timeSlot1Vec]
  split_ifs <;> norm_num

/-- Predicate on 2-point Schwartz tests vanishing on the causal complement `{0 ≤ minkowskiSq4}`. -/
private def SpacelikeVanish2 (G : SchwartzMap (SpacetimeN 2) ℂ) : Prop :=
  ∀ x : SpacetimeN 2, 0 ≤ minkowskiSq4 (x 1 - x 0) → G x = 0

private lemma spacelikeVanish2_lineDeriv {G : SchwartzMap (SpacetimeN 2) ℂ}
    (hG : SpacelikeVanish2 G) :
    SpacelikeVanish2 (LineDeriv.lineDerivOp timeSlot1Vec G) := by
  intro x hx
  let v : Spacetime4 := x 1 - x 0
  let σ : ℝ := if 0 ≤ v 0 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_v0 : 0 ≤ σ * v 0 := by
    dsimp [σ]
    split_ifs with h
    · linarith
    · linarith
  let γ : ℝ → SpacetimeN 2 := fun t ↦ x + (t * σ) • timeSlot1Vec
  have hγ_zero : ∀ t ∈ Set.Ici (0 : ℝ), G (γ t) = 0 := by
    intro t ht
    refine hG (γ t) ?_
    have hdiff : γ t 1 - γ t 0 = ![v 0 + t * σ, v 1, v 2, v 3] := by
      ext μ
      fin_cases μ <;> simp [γ, timeSlot1Vec, v]; ring
    rw [hdiff]
    unfold minkowskiSq4 at hx ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    have ht0 : 0 ≤ t := ht
    have h1 : (v 0 + t * σ) ^ 2 = (v 0) ^ 2 + 2 * t * (σ * v 0) + t ^ 2 * σ ^ 2 := by ring
    rw [h1, hσ_sq]
    nlinarith [mul_nonneg ht0 hσ_v0, sq_nonneg t]
  have hderiv_path : HasDerivAt (fun t : ℝ ↦ G (γ t))
      (σ • (LineDeriv.lineDerivOp timeSlot1Vec G x)) 0 := by
    have hγ' : HasDerivAt γ (σ • timeSlot1Vec) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t * σ) • timeSlot1Vec) (σ • timeSlot1Vec) 0 := by
        simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const σ).smul_const timeSlot1Vec
      simpa [γ, zero_mul, zero_smul, add_zero] using hlin.const_add x
    have hG' : HasFDerivAt G (fderiv ℝ G x) (γ 0) := by
      simpa [γ] using G.hasFDerivAt x
    have hcomp := hG'.comp_hasDerivAt 0 hγ'
    have hval : (fderiv ℝ G x) (σ • timeSlot1Vec) = σ • (LineDeriv.lineDerivOp timeSlot1Vec G x) := by
      rw [map_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rwa [hval] at hcomp
  let u_seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hu_pos : ∀ k : ℕ, 0 < u_seq k := fun k ↦ by dsimp [u_seq]; positivity
  have hu_tend : Tendsto u_seq atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [u_seq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Filter.Eventually.of_forall fun k ↦ (hu_pos k).ne')
  have hslope_tend := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_path).comp hu_tend
  have hslope_zero : ((fun t : ℝ ↦ t⁻¹ • (G (γ (0 + t)) - G (γ 0))) ∘ u_seq) = fun _ ↦ 0 := by
    funext k
    dsimp only [Function.comp_apply]
    rw [zero_add, hγ_zero (u_seq k) (hu_pos k).le, hγ_zero 0 (le_rfl : (0 : ℝ) ≤ 0), sub_self, smul_zero]
  rw [hslope_zero] at hslope_tend
  have heq : σ • (LineDeriv.lineDerivOp timeSlot1Vec G x) = 0 :=
    tendsto_nhds_unique hslope_tend tendsto_const_nhds
  exact (smul_eq_zero.mp heq).resolve_left hσ_ne

/-- Light-cone flatness + rapid Schwartz decay on `{minkowskiSq4 < 0}`: for every `N : ℕ`,
    `(1 + ‖x‖)^9 * ‖G x‖ ≤ C * r^N` wherever `r = √(-minkowskiSq4 (x 1 - x 0)) ≤ 1`. -/
private lemma spacelikeVanish2_flat_bound (N : ℕ) :
    ∀ (G : SchwartzMap (SpacetimeN 2) ℂ), SpacelikeVanish2 G →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : SpacetimeN 2,
        minkowskiSq4 (x 1 - x 0) < 0 →
        Real.sqrt (-minkowskiSq4 (x 1 - x 0)) ≤ 1 →
        (1 + ‖x‖) ^ 9 * ‖G x‖ ≤ C * (Real.sqrt (-minkowskiSq4 (x 1 - x 0))) ^ N := by
  induction N with
  | zero =>
    intro G _
    let C₀ : ℝ := (2 : ℝ) ^ 9 *
      (Finset.Iic ((9, 0) : ℕ × ℕ)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) G
    have hC₀_nn : 0 ≤ C₀ := by positivity
    refine ⟨C₀, hC₀_nn, fun x _ _ ↦ ?_⟩
    rw [pow_zero, mul_one]
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (9, 0))
      (k := 9) (n := 0) le_rfl le_rfl G x
    rwa [norm_iteratedFDeriv_zero] at h
  | succ N ih =>
    intro G hG
    let G' : SchwartzMap (SpacetimeN 2) ℂ := LineDeriv.lineDerivOp timeSlot1Vec G
    have hG' : SpacelikeVanish2 G' := spacelikeVanish2_lineDeriv hG
    obtain ⟨C', hC'_nn, hC'⟩ := ih G' hG'
    refine ⟨(2 : ℝ) ^ 9 * C', by positivity, fun x hsp hr_le1 ↦ ?_⟩
    let v : Spacetime4 := x 1 - x 0
    let r : ℝ := Real.sqrt (-minkowskiSq4 v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hsp)
    have hr_sq : r ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 - (v 0) ^ 2 := by
      have h1 : r ^ 2 = -minkowskiSq4 v := Real.sq_sqrt (neg_pos.mpr hsp).le
      unfold minkowskiSq4 at h1
      linarith
    let s : ℝ := Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
    have hs_sq : s ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := Real.sq_sqrt (by positivity)
    have hs_ge_r : r ≤ s := by
      have hle : r ^ 2 ≤ s ^ 2 := by nlinarith [hr_sq, hs_sq, sq_nonneg (v 0)]
      exact ( sq_le_sq.mp hle |> fun h ↦ by rwa [abs_of_pos hr_pos, abs_of_nonneg (Real.sqrt_nonneg _)] at h )
    have habs_lt_s : |v 0| < s := by
      have hlt : (v 0) ^ 2 < s ^ 2 := by nlinarith [hr_sq, hs_sq, sq_pos_of_pos hr_pos]
      have h := sq_lt_sq.mp hlt
      rwa [abs_of_pos (lt_of_lt_of_le hr_pos hs_ge_r)] at h
    let σ : ℝ := if 0 ≤ v 0 then 1 else -1
    have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hv0_eq : v 0 * σ = |v 0| := by
      dsimp [σ]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
    let t₀ : ℝ := s - |v 0|
    have ht₀_pos : 0 < t₀ := sub_pos.mpr habs_lt_s
    have ht₀_le_r : t₀ ≤ r := by
      have hprod : t₀ * (s + |v 0|) = r ^ 2 := by
        dsimp [t₀]
        have hv0_sq : |v 0| ^ 2 = (v 0) ^ 2 := sq_abs (v 0)
        nlinarith [hr_sq, hs_sq, hv0_sq]
      have hsum_ge : r ≤ s + |v 0| := by linarith [hs_ge_r, abs_nonneg (v 0)]
      nlinarith [ht₀_pos, hr_pos]
    let γ : ℝ → SpacetimeN 2 := fun t ↦ x + (t * σ) • timeSlot1Vec
    have hγ_diff_vec : ∀ t : ℝ, γ t 1 - γ t 0 = ![v 0 + t * σ, v 1, v 2, v 3] := by
      intro t; ext μ; fin_cases μ <;> simp [γ, timeSlot1Vec, v]; ring
    have hγ_t₀_cone : minkowskiSq4 (γ t₀ 1 - γ t₀ 0) = 0 := by
      rw [hγ_diff_vec t₀]
      unfold minkowskiSq4
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      have hsum_sq : (v 0 + t₀ * σ) ^ 2 = s ^ 2 := by
        have h1 : (v 0 + t₀ * σ) * σ = s := by
          calc (v 0 + t₀ * σ) * σ = v 0 * σ + t₀ * σ ^ 2 := by ring
            _ = |v 0| + (s - |v 0|) * 1 := by rw [hv0_eq, hσ_sq]
            _ = s := by ring
        calc (v 0 + t₀ * σ) ^ 2 = (v 0 + t₀ * σ) ^ 2 * σ ^ 2 := by rw [hσ_sq, mul_one]
          _ = ((v 0 + t₀ * σ) * σ) ^ 2 := by ring
          _ = s ^ 2 := by rw [h1]
      linarith [hs_sq, hsum_sq]
    have hG_t₀ : G (γ t₀) = 0 := hG (γ t₀) (by linarith [hγ_t₀_cone])
    let M_bnd : ℝ := ((2 : ℝ) ^ 9 * C' * r ^ N) / (1 + ‖x‖) ^ 9
    have hderiv_γ : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ G (γ u)) (σ • G' (γ t)) t := by
      intro t
      have hγ' : HasDerivAt γ (σ • timeSlot1Vec) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ (u * σ) • timeSlot1Vec) (σ • timeSlot1Vec) t := by
          simpa [one_mul] using ((hasDerivAt_id t).mul_const σ).smul_const timeSlot1Vec
        simpa [γ] using hlin.const_add x
      have hcomp := (G.hasFDerivAt (γ t)).comp_hasDerivAt t hγ'
      have hval : (fderiv ℝ G (γ t)) (σ • timeSlot1Vec) = σ • G' (γ t) := by
        rw [map_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rwa [hval] at hcomp
    have hnorm_le : ∀ t ∈ Set.Icc (0 : ℝ) t₀, ‖σ • G' (γ t)‖ ≤ M_bnd := by
      intro t ht
      rw [norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      by_cases hlt : t < t₀
      · have hmsq_t : minkowskiSq4 (γ t 1 - γ t 0) = (|v 0| + t) ^ 2 - s ^ 2 := by
          rw [hγ_diff_vec t]
          unfold minkowskiSq4
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
          have h1 : (v 0 + t * σ) ^ 2 = (|v 0| + t) ^ 2 := by
            have h2 : (v 0 + t * σ) * σ = |v 0| + t := by
              calc (v 0 + t * σ) * σ = v 0 * σ + t * σ ^ 2 := by ring
                _ = |v 0| + t := by rw [hv0_eq, hσ_sq, mul_one]
            calc (v 0 + t * σ) ^ 2 = (v 0 + t * σ) ^ 2 * σ ^ 2 := by rw [hσ_sq, mul_one]
              _ = ((v 0 + t * σ) * σ) ^ 2 := by ring
              _ = (|v 0| + t) ^ 2 := by rw [h2]
          linarith [hs_sq, h1]
        have hsp_t : minkowskiSq4 (γ t 1 - γ t 0) < 0 := by
          rw [hmsq_t]
          have hsum_lt : |v 0| + t < s := by dsimp [t₀] at hlt; linarith
          have hsum_nn : 0 ≤ |v 0| + t := add_nonneg (abs_nonneg _) ht.1
          nlinarith
        have hr_t_le : Real.sqrt (-minkowskiSq4 (γ t 1 - γ t 0)) ≤ r := by
          apply Real.sqrt_le_sqrt
          rw [hmsq_t]
          have hv0_sq : |v 0| ^ 2 = (v 0) ^ 2 := sq_abs (v 0)
          have hmsq_v : minkowskiSq4 v = (v 0) ^ 2 - s ^ 2 := by
            unfold minkowskiSq4; linarith [hs_sq]
          rw [hmsq_v]
          nlinarith [hv0_sq, ht.1, abs_nonneg (v 0)]
        have hnorm_x : 1 + ‖x‖ ≤ 2 * (1 + ‖γ t‖) := by
          have htri : ‖x‖ ≤ ‖γ t‖ + ‖(t * σ) • timeSlot1Vec‖ := by
            have hx_eq : x = γ t - (t * σ) • timeSlot1Vec := by simp [γ]
            rw [hx_eq]
            exact norm_sub_le _ _
          have hsmul_le : ‖(t * σ) • timeSlot1Vec‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs, mul_one, abs_of_nonneg ht.1]
            calc t * ‖timeSlot1Vec‖ ≤ 1 * 1 :=
                  mul_le_mul (ht.2.trans (ht₀_le_r.trans hr_le1)) norm_timeSlot1Vec_le
                    (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          linarith [norm_nonneg (γ t)]
        have hpow9 : (1 + ‖x‖) ^ 9 ≤ (2 : ℝ) ^ 9 * (1 + ‖γ t‖) ^ 9 := by
          calc (1 + ‖x‖) ^ 9 ≤ (2 * (1 + ‖γ t‖)) ^ 9 :=
                pow_le_pow_left₀ (by positivity) hnorm_x 9
            _ = (2 : ℝ) ^ 9 * (1 + ‖γ t‖) ^ 9 := mul_pow 2 _ 9
        have hih := hC' (γ t) hsp_t (hr_t_le.trans hr_le1)
        have hpowN : (Real.sqrt (-minkowskiSq4 (γ t 1 - γ t 0))) ^ N ≤ r ^ N :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_t_le N
        have hprod : (1 + ‖x‖) ^ 9 * ‖G' (γ t)‖ ≤ (2 : ℝ) ^ 9 * C' * r ^ N := by
          calc (1 + ‖x‖) ^ 9 * ‖G' (γ t)‖
              ≤ (2 : ℝ) ^ 9 * ((1 + ‖γ t‖) ^ 9 * ‖G' (γ t)‖) := by
                have := mul_le_mul_of_nonneg_right hpow9 (norm_nonneg (G' (γ t)))
                linarith
            _ ≤ (2 : ℝ) ^ 9 * (C' * (Real.sqrt (-minkowskiSq4 (γ t 1 - γ t 0))) ^ N) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ ≤ (2 : ℝ) ^ 9 * (C' * r ^ N) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpowN hC'_nn) (by positivity)
            _ = (2 : ℝ) ^ 9 * C' * r ^ N := by ring
        exact (le_div_iff₀ (by positivity : 0 < (1 + ‖x‖) ^ 9)).mpr (by linarith [hprod])
      · have hteq : t = t₀ := le_antisymm ht.2 (not_lt.mp hlt)
        subst hteq
        rw [hG' (γ t₀) (by linarith [hγ_t₀_cone]), norm_zero]
        dsimp [M_bnd]
        positivity
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ ↦ G (γ u)) (f' := fun u : ℝ ↦ σ • G' (γ u))
      (s := Set.Icc 0 t₀) (fun u _ ↦ (hderiv_γ u).hasDerivWithinAt)
      hnorm_le (convex_Icc 0 t₀) (Set.left_mem_Icc.mpr ht₀_pos.le)
      (Set.right_mem_Icc.mpr ht₀_pos.le)
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hG_t₀, hγ0, zero_sub, norm_neg, Real.norm_eq_abs, sub_zero,
      abs_of_pos ht₀_pos] at hmvt
    have hmul := mul_le_mul_of_nonneg_left hmvt (by positivity : 0 ≤ (1 + ‖x‖) ^ 9)
    have hrhs : (1 + ‖x‖) ^ 9 * (M_bnd * t₀) = ((2 : ℝ) ^ 9 * C' * r ^ N) * t₀ := by
      dsimp [M_bnd]
      have hpos : ((1 + ‖x‖) ^ 9 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hrhs] at hmul
    calc (1 + ‖x‖) ^ 9 * ‖G x‖ ≤ ((2 : ℝ) ^ 9 * C' * r ^ N) * t₀ := hmul
      _ ≤ ((2 : ℝ) ^ 9 * C' * r ^ N) * r :=
          mul_le_mul_of_nonneg_left ht₀_le_r (by positivity)
      _ = ((2 : ℝ) ^ 9 * C') * r ^ (N + 1) := by ring

/-- Pointwise tempered-growth majorant `r^N * exp(-r u) ≤ N^N * (1 + u)^(-N)` for `0 < r ≤ 1`,
    `0 ≤ u`, and `1 ≤ N`. -/
private lemma rpow_exp_neg_le_one_add_inv {r u : ℝ} {N : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hu : 0 ≤ u) (hN : 1 ≤ N) :
    r ^ N * Real.exp (-r * u) ≤ (N : ℝ) ^ N * (1 + u) ^ (-(N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hstep1 : r * (1 + u) / (N : ℝ) ≤ Real.exp (r * u / (N : ℝ)) := by
    have hle1 : r / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (hr1.trans hN_ge1)
    have hsplit : r * (1 + u) / (N : ℝ) ≤ r * u / (N : ℝ) + 1 := by
      have : r * (1 + u) / (N : ℝ) = r / (N : ℝ) + r * u / (N : ℝ) := by ring
      linarith
    exact hsplit.trans (Real.add_one_le_exp (r * u / (N : ℝ)))
  have hpow : (r * (1 + u) / (N : ℝ)) ^ N ≤ Real.exp (r * u) := by
    calc (r * (1 + u) / (N : ℝ)) ^ N
        ≤ (Real.exp (r * u / (N : ℝ))) ^ N :=
          pow_le_pow_left₀ (by positivity) hstep1 N
      _ = Real.exp ((N : ℝ) * (r * u / (N : ℝ))) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (r * u) := by
          congr 1; field_simp [hN_pos.ne']
  have hdiv_pow : (r * (1 + u) / (N : ℝ)) ^ N =
      r ^ N * (1 + u) ^ N / (N : ℝ) ^ N := by
    rw [div_pow, mul_pow]
  rw [hdiv_pow, div_le_iff₀ (pow_pos hN_pos N)] at hpow
  have hrpow : (1 + u) ^ (-(N : ℝ)) = ((1 + u) ^ N)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hrpow]
  have h1u_pos : 0 < (1 + u) ^ N := pow_pos (by linarith) N
  have hmul := mul_le_mul_of_nonneg_right hpow (mul_nonneg (Real.exp_pos (-r * u)).le (inv_nonneg.mpr h1u_pos.le))
  have hlhs : r ^ N * (1 + u) ^ N * (Real.exp (-r * u) * ((1 + u) ^ N)⁻¹) =
      r ^ N * Real.exp (-r * u) := by
    field_simp [h1u_pos.ne']
  have hrhs : Real.exp (r * u) * (N : ℝ) ^ N * (Real.exp (-r * u) * ((1 + u) ^ N)⁻¹) =
      (N : ℝ) ^ N * ((1 + u) ^ N)⁻¹ := by
    have hexp : Real.exp (r * u) * Real.exp (-r * u) = 1 := by
      rw [← Real.exp_add]
      have : r * u + -r * u = 0 := by ring
      rw [this, Real.exp_zero]
    calc Real.exp (r * u) * (N : ℝ) ^ N * (Real.exp (-r * u) * ((1 + u) ^ N)⁻¹)
        = (Real.exp (r * u) * Real.exp (-r * u)) * ((N : ℝ) ^ N * ((1 + u) ^ N)⁻¹) := by ring
      _ = (N : ℝ) ^ N * ((1 + u) ^ N)⁻¹ := by rw [hexp, one_mul]
  rwa [hlhs, hrhs] at hmul

private lemma integral_permEquivN (n : ℕ) (perm : Equiv.Perm (Fin n)) (g : SpacetimeN n → ℂ) :
    ∫ x : SpacetimeN n, g (permEquivN n perm x) = ∫ x : SpacetimeN n, g x := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) perm.symm)
      (volume : Measure (SpacetimeN n)) volume :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ (volume : Measure Spacetime4)) perm.symm
  have hfun : ∀ x : SpacetimeN n,
      MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) perm.symm x =
        permEquivN n perm x := by
    intro x
    funext k
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ Spacetime4) perm.symm x (perm k)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have h := MeasurePreserving.integral_comp' hmp g
  simpa only [hfun] using h

/-- **2-POINT SPACELIKE LOCALITY OF LORENTZ-INVARIANT CONE KERNELS (`temperedConeKernel1_locality_of_lorentz`, `P5`):**
    Every `K : TemperedConeKernel4D 1` whose `tubeFn` is `ProperOrthochronousLorentz4`-invariant on
    `ForwardTubeSet 1` satisfies full 2-point spacelike local commutativity `hWightman_locality`. -/
theorem temperedConeKernel1_locality_of_lorentz (K : TemperedConeKernel4D 1)
    (hT_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) {ζ : Fin 1 → Fin 4 → ℂ},
      ζ ∈ ForwardTubeSet 1 → K.tubeFn (lorentzTubeAct 1 Λ ζ) = K.tubeFn ζ)
    (i : Fin 2) (hi : i.1 + 1 < 2) (F : SchwartzMap (SpacetimeN 2) ℂ)
    (hF : ∀ x : SpacetimeN 2, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) :
    K.wightman (schwartzPermN 2 (Equiv.swap i ⟨i.1 + 1, hi⟩) F) = K.wightman F := by
  have hi0 : i = 0 := Fin.ext (by have := i.2; omega)
  have hi1 : (⟨i.1 + 1, hi⟩ : Fin 2) = 1 := Fin.ext (by dsimp; have := i.2; omega)
  have hswap : Equiv.swap i ⟨i.1 + 1, hi⟩ = Equiv.swap (0 : Fin 2) 1 := by congr 1
  have hF01 : ∀ x : SpacetimeN 2, F x ≠ 0 → minkowskiSq4 (x 0 - x 1) < 0 := fun x hx ↦ by
    have h := hF x hx
    rw [hi1, hi0] at h
    exact h
  rw [hswap]
  have hF_vanish : SpacelikeVanish2 F := by
    intro x hx
    by_contra hne
    have hsp := hF01 x hne
    have hsymm : minkowskiSq4 (x 1 - x 0) = minkowskiSq4 (x 0 - x 1) := by
      unfold minkowskiSq4; simp; ring
    linarith
  let η₀ : Spacetime4 := ![1, 0, 0, 0]
  have hη₀ : η₀ ∈ ForwardCone4D := by
    refine ⟨by simp [η₀], ?_⟩
    simp [η₀, minkowskiSq4]
  let F_sw : SchwartzMap (SpacetimeN 2) ℂ := schwartzPermN 2 (Equiv.swap 0 1) F
  have hL := K.tube_wightman_boundary η₀ hη₀ F_sw
  have hR := K.tube_wightman_boundary η₀ hη₀ F
  -- Rewrite the swapped boundary integral by `permEquivN 2 (Equiv.swap 0 1)`.
  have hL_eq : ∀ {ε : ℝ}, 0 < ε →
      (∫ x : SpacetimeN 2, F_sw x * K.tubeFn (minkowskiTubeDiff 1 η₀ ε x)) =
        ∫ x : SpacetimeN 2, F x *
          K.tubeFn (fun _ μ ↦ ((-(x 1 - x 0) μ : ℝ) : ℂ) +
            Complex.I * ((ε * η₀ μ : ℝ) : ℂ)) := by
    intro ε _
    rw [← integral_permEquivN 2 (Equiv.swap (0 : Fin 2) 1)
      (fun y : SpacetimeN 2 ↦ F_sw y * K.tubeFn (minkowskiTubeDiff 1 η₀ ε y))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hF_app : F_sw (permEquivN 2 (Equiv.swap 0 1) x) = F x := by
      change F (permEquivN 2 (Equiv.swap 0 1) (permEquivN 2 (Equiv.swap 0 1) x)) = F x
      congr 1
      ext k μ
      simp [permEquivN]
    have htube_app : minkowskiTubeDiff 1 η₀ ε (permEquivN 2 (Equiv.swap 0 1) x) =
        fun _ μ ↦ ((-(x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₀ μ : ℝ) : ℂ) := by
      ext j μ
      fin_cases j
      dsimp [minkowskiTubeDiff, permEquivN]
      have hs0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := Equiv.swap_apply_left 0 1
      have hs1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := Equiv.swap_apply_right 0 1
      change (((x ((Equiv.swap (0 : Fin 2) 1) 1) μ - x ((Equiv.swap (0 : Fin 2) 1) 0) μ : ℝ) : ℂ) +
          Complex.I * ((ε * η₀ μ : ℝ) : ℂ)) = _
      rw [hs0, hs1]
      push_cast; ring
    dsimp only
    rw [hF_app, htube_app]
  -- Prepare the `ε`-independent `L¹(SpacetimeN 2)` majorant via `spacelikeVanish2_flat_bound`.
  let L_pow : ℕ := K.μ.integrablePower
  let N : ℕ := L_pow + 1
  have hN_ge1 : 1 ≤ N := Nat.le_add_left 1 L_pow
  obtain ⟨C_flat, hC_flat_nn, hC_flat⟩ := spacelikeVanish2_flat_bound N F hF_vanish
  let C_sem : ℝ := (2 : ℝ) ^ 9 *
    (Finset.Iic ((9, 0) : ℕ × ℕ)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) F
  have hC_sem_nn : 0 ≤ C_sem := by positivity
  let I_exp1 : ℝ := ∫ p : SpacetimeN 1, Real.exp (-∑ j : Fin 1, p j 0) ∂K.μ
  let I_temp : ℝ := ∫ p : SpacetimeN 1, (1 + ‖p‖) ^ (-(L_pow : ℝ)) ∂K.μ
  have hI_exp1_nn : 0 ≤ I_exp1 :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hI_temp_nn : 0 ≤ I_temp :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  let C_tot : ℝ := C_sem * I_exp1 + C_flat * ((N : ℝ) ^ N * I_temp)
  let dom : SpacetimeN 2 → ℝ := fun x ↦ C_tot * (1 + ‖x‖) ^ (-(9 : ℝ))
  have hdom_int : Integrable dom (volume : Measure (SpacetimeN 2)) := by
    refine (integrable_one_add_norm ?_).const_mul C_tot
    have hfr : Module.finrank ℝ (SpacetimeN 2) = 8 := by
      simp [SpacetimeN, Spacetime4, Module.finrank_pi_fintype]
    rw [hfr]
    norm_num
  have htube_bound : ∀ {v : Spacetime4} (hv : minkowskiSq4 v < 0) {ε : ℝ} (hε : 0 < ε),
      ‖K.tubeFn (fun _ μ ↦ ((v μ : ℝ) : ℂ) + Complex.I * ((ε * η₀ μ : ℝ) : ℂ))‖ ≤
        ∫ p : SpacetimeN 1, Real.exp (-Real.sqrt (-minkowskiSq4 v) * p 0 0) ∂K.μ := by
    intro v hv ε hε
    let r : ℝ := Real.sqrt (-minkowskiSq4 v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hv)
    let s : ℝ := Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
    let a : ℝ := ε * (s / r)
    let b : ℝ := -(ε * (v 0 / r))
    have hbhw := tubeFn1_spacelike_bhw K.tubeFn_differentiableOn hT_lorentz hv hε
    dsimp only at hbhw
    rw [show (fun (_ : Fin 1) μ ↦ (v μ : ℂ) + Complex.I * ((ε * η₀ μ : ℝ) : ℂ)) =
        (fun _ μ ↦ (v μ : ℂ) + Complex.I * ((ε * (![1, 0, 0, 0] : Spacetime4) μ : ℝ) : ℂ)) from rfl,
      hbhw]
    let ζ_r : Fin 1 → Fin 4 → ℂ :=
      fun _ ↦ ![(-b : ℂ) + Complex.I * (r : ℂ), (-a : ℂ), 0, 0]
    have hζ_r_mem : ζ_r ∈ ForwardTubeSet 1 := by
      intro j; fin_cases j
      have him : imVec4 (ζ_r 0) = ![r, 0, 0, 0] := by
        ext μ; fin_cases μ <;> simp [ζ_r, imVec4]
      rw [him]
      exact ⟨by simp [hr_pos], by simp [minkowskiSq4]; positivity⟩
    calc ‖K.tubeFn ζ_r‖
        ≤ ∫ p : SpacetimeN 1, ‖Complex.exp (tubePhaseCLM 1 p ζ_r)‖ ∂K.μ :=
          norm_integral_le_integral_norm _
      _ = ∫ p : SpacetimeN 1, Real.exp (-Real.sqrt (-minkowskiSq4 v) * p 0 0) ∂K.μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          dsimp only
          rw [norm_cexp_tubePhaseCLM]
          congr 1
          have him : imVec4 (ζ_r 0) = ![r, 0, 0, 0] := by
            ext μ; fin_cases μ <;> simp [ζ_r, imVec4]
          simp [Fin.sum_univ_one, him, minkowskiInner4, r]
          ring
  have hpt_bound : ∀ (x : SpacetimeN 2) {ε : ℝ} (hε : 0 < ε) (sgn : ℝ) (hsgn : sgn ^ 2 = 1),
      ‖F x * K.tubeFn (fun _ μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) +
        Complex.I * ((ε * η₀ μ : ℝ) : ℂ))‖ ≤ dom x := by
    intro x ε hε sgn hsgn
    by_cases hFx : F x = 0
    · rw [hFx, zero_mul, norm_zero]
      dsimp [dom, C_tot]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    · have hsp0 : minkowskiSq4 (x 0 - x 1) < 0 := by
        simpa [hi0, hi1] using hF x hFx
      have hsp : minkowskiSq4 (x 1 - x 0) < 0 := by
        have : minkowskiSq4 (x 1 - x 0) = minkowskiSq4 (x 0 - x 1) := by
          unfold minkowskiSq4; simp; ring
        linarith
      let v : Spacetime4 := sgn • (x 1 - x 0)
      have hv_sq : minkowskiSq4 v = minkowskiSq4 (x 1 - x 0) := by
        unfold minkowskiSq4; dsimp [v]
        linear_combination ((x 1 0 - x 0 0) ^ 2 - (x 1 1 - x 0 1) ^ 2 -
          (x 1 2 - x 0 2) ^ 2 - (x 1 3 - x 0 3) ^ 2) * hsgn
      have hv_sp : minkowskiSq4 v < 0 := hv_sq.symm ▸ hsp
      let r : ℝ := Real.sqrt (-minkowskiSq4 (x 1 - x 0))
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hsp)
      have htb := htube_bound hv_sp hε
      rw [hv_sq] at htb
      rw [norm_mul]
      have hprod_le : (1 + ‖x‖) ^ 9 *
          (‖F x‖ * ‖K.tubeFn (fun _ μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) +
            Complex.I * ((ε * η₀ μ : ℝ) : ℂ))‖) ≤ C_tot := by
        rcases lt_or_ge 1 r with hr_gt1 | hr_le1
        · have hsem : (1 + ‖x‖) ^ 9 * ‖F x‖ ≤ C_sem := by
            have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (9, 0))
              (k := 9) (n := 0) le_rfl le_rfl F x
            rwa [norm_iteratedFDeriv_zero] at h
          have hint_r : Integrable (fun p : SpacetimeN 1 ↦ Real.exp (-r * p 0 0)) K.μ := by
            simpa [Fin.sum_univ_one, pow_zero, one_mul] using K.integrable_pow_exp_neg hr_pos 0
          have hint_1 : Integrable (fun p : SpacetimeN 1 ↦ Real.exp (-∑ j : Fin 1, p j 0)) K.μ := by
            simpa [one_mul, pow_zero] using K.integrable_pow_exp_neg one_pos 0
          have hI_le : (∫ p : SpacetimeN 1, Real.exp (-r * p 0 0) ∂K.μ) ≤ I_exp1 := by
            refine integral_mono_ae hint_r hint_1 ?_
            filter_upwards [K.hCone] with p hp
            simp only [Fin.sum_univ_one]
            exact Real.exp_le_exp.mpr (by nlinarith [(hp 0).1, hr_gt1])
          have h1 : (1 + ‖x‖) ^ 9 * ‖F x‖ *
              ‖K.tubeFn (fun _ μ ↦ ((v μ : ℝ) : ℂ) + Complex.I * ((ε * η₀ μ : ℝ) : ℂ))‖ ≤
              C_sem * I_exp1 :=
            mul_le_mul hsem (htb.trans hI_le) (norm_nonneg _) hC_sem_nn
          have hadd_nn : 0 ≤ C_flat * ((N : ℝ) ^ N * I_temp) := by positivity
          dsimp [C_tot, v] at h1 ⊢
          linarith
        · have hfl := hC_flat x hsp hr_le1
          have hint_r : Integrable (fun p : SpacetimeN 1 ↦ Real.exp (-r * p 0 0)) K.μ := by
            simpa [Fin.sum_univ_one, pow_zero, one_mul] using K.integrable_pow_exp_neg hr_pos 0
          have hint_temp : Integrable (fun p : SpacetimeN 1 ↦ (1 + ‖p‖) ^ (-(L_pow : ℝ))) K.μ :=
            Measure.integrable_pow_neg_integrablePower K.μ
          have hrI_le : r ^ N * (∫ p : SpacetimeN 1, Real.exp (-r * p 0 0) ∂K.μ) ≤
              (N : ℝ) ^ N * I_temp := by
            rw [← integral_const_mul]
            dsimp [I_temp]
            rw [← integral_const_mul]
            refine integral_mono_ae (hint_r.const_mul (r ^ N)) (hint_temp.const_mul ((N : ℝ) ^ N)) ?_
            filter_upwards [K.hCone] with p hp
            have hp0_nn : 0 ≤ p 0 0 := (hp 0).1
            have hp_norm : ‖p‖ ≤ p 0 0 := by
              simpa [Fin.sum_univ_one] using closedForwardCone4D_norm_le_sum_zero hp
            have hstep := rpow_exp_neg_le_one_add_inv hr_pos hr_le1 hp0_nn hN_ge1
            have hmon : (1 + p 0 0) ^ (-(N : ℝ)) ≤ (1 + ‖p‖) ^ (-(L_pow : ℝ)) := by
              have hbase : 1 + ‖p‖ ≤ 1 + p 0 0 := by linarith
              have h1 : (1 + p 0 0) ^ (-(N : ℝ)) ≤ (1 + ‖p‖) ^ (-(N : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hbase
                  (neg_nonpos.mpr (Nat.cast_nonneg N))
              have hexp_le : -(N : ℝ) ≤ -(L_pow : ℝ) := by
                dsimp [N]; push_cast; linarith
              have h2 : (1 + ‖p‖) ^ (-(N : ℝ)) ≤ (1 + ‖p‖) ^ (-(L_pow : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg p]) hexp_le
              exact h1.trans h2
            exact hstep.trans (mul_le_mul_of_nonneg_left hmon (by positivity))
          have h1 : (1 + ‖x‖) ^ 9 * ‖F x‖ *
              ‖K.tubeFn (fun _ μ ↦ ((v μ : ℝ) : ℂ) + Complex.I * ((ε * η₀ μ : ℝ) : ℂ))‖ ≤
              C_flat * ((N : ℝ) ^ N * I_temp) := by
            calc (1 + ‖x‖) ^ 9 * ‖F x‖ *
                  ‖K.tubeFn (fun _ μ ↦ ((v μ : ℝ) : ℂ) + Complex.I * ((ε * η₀ μ : ℝ) : ℂ))‖
                ≤ (C_flat * r ^ N) * (∫ p : SpacetimeN 1, Real.exp (-r * p 0 0) ∂K.μ) :=
                  mul_le_mul hfl htb (norm_nonneg _) (by positivity)
              _ = C_flat * (r ^ N * ∫ p : SpacetimeN 1, Real.exp (-r * p 0 0) ∂K.μ) := by ring
              _ ≤ C_flat * ((N : ℝ) ^ N * I_temp) :=
                  mul_le_mul_of_nonneg_left hrI_le hC_flat_nn
          have hadd_nn : 0 ≤ C_sem * I_exp1 := by positivity
          dsimp [C_tot, v] at h1 ⊢
          linarith
      have hrpow9 : (1 + ‖x‖) ^ (-(9 : ℝ)) = ((1 + ‖x‖) ^ 9)⁻¹ := by
        rw [Real.rpow_neg (by positivity)]
        norm_num
      dsimp [dom]
      rw [hrpow9]
      have hpos9 : 0 < (1 + ‖x‖) ^ 9 := by positivity
      calc ‖F x‖ * ‖K.tubeFn (fun _ μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) +
              Complex.I * ((ε * η₀ μ : ℝ) : ℂ))‖
          = ((1 + ‖x‖) ^ 9 * (‖F x‖ * ‖K.tubeFn (fun _ μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) +
              Complex.I * ((ε * η₀ μ : ℝ) : ℂ))‖)) * ((1 + ‖x‖) ^ 9)⁻¹ := by
            field_simp [hpos9.ne']
        _ ≤ C_tot * ((1 + ‖x‖) ^ 9)⁻¹ :=
            mul_le_mul_of_nonneg_right hprod_le (inv_nonneg.mpr hpos9.le)
  -- Common `ε → 0⁺` limit via Dominated Convergence!
  let limFn : SpacetimeN 2 → ℂ := fun x ↦
    F x * K.tubeFn (fun _ ↦ ![Complex.I * ((Real.sqrt (-minkowskiSq4 (x 1 - x 0)) : ℝ) : ℂ), 0, 0, 0])
  have htend_sgn : ∀ (sgn : ℝ) (hsgn : sgn ^ 2 = 1),
      Filter.Tendsto
        (fun ε : ℝ ↦ ∫ x : SpacetimeN 2,
          F x * K.tubeFn (fun _ μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) +
            Complex.I * ((ε * η₀ μ : ℝ) : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ x : SpacetimeN 2, limFn x)) := by
    intro sgn hsgn
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      have hcont_tube : Continuous (fun x : SpacetimeN 2 ↦
          K.tubeFn (fun _ μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) +
            Complex.I * ((ε * η₀ μ : ℝ) : ℂ))) := by
        have hmap : Continuous (fun x : SpacetimeN 2 ↦
            (fun (_ : Fin 1) (μ : Fin 4) ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) +
              Complex.I * ((ε * η₀ μ : ℝ) : ℂ))) := by
          fun_prop
        refine K.tubeFn_differentiableOn.continuousOn.comp_continuous hmap fun x j ↦ ?_
        fin_cases j
        have him : imVec4 (fun μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) +
            Complex.I * ((ε * η₀ μ : ℝ) : ℂ)) = ε • η₀ := by
          ext μ; simp [imVec4]
        rw [him]
        exact ⟨mul_pos hε' hη₀.1, by simp [η₀, minkowskiSq4]; positivity⟩
      exact (F.continuous.mul hcont_tube).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Filter.Eventually.of_forall fun x ↦ hpt_bound x hε sgn hsgn
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hFx : F x = 0
      · simp [limFn, hFx]
      · have hsp0 : minkowskiSq4 (x 0 - x 1) < 0 := by simpa [hi0, hi1] using hF x hFx
        have hsp : minkowskiSq4 (x 1 - x 0) < 0 := by
          have : minkowskiSq4 (x 1 - x 0) = minkowskiSq4 (x 0 - x 1) := by
            unfold minkowskiSq4; simp; ring
          linarith
        let v : Spacetime4 := sgn • (x 1 - x 0)
        have hv_sq : minkowskiSq4 v = minkowskiSq4 (x 1 - x 0) := by
          unfold minkowskiSq4; dsimp [v]
          linear_combination ((x 1 0 - x 0 0) ^ 2 - (x 1 1 - x 0 1) ^ 2 -
            (x 1 2 - x 0 2) ^ 2 - (x 1 3 - x 0 3) ^ 2) * hsgn
        have hv_sp : minkowskiSq4 v < 0 := hv_sq.symm ▸ hsp
        let r : ℝ := Real.sqrt (-minkowskiSq4 (x 1 - x 0))
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hsp)
        let s_v : ℝ := Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
        let ζ_lim : Fin 1 → Fin 4 → ℂ := fun _ ↦ ![Complex.I * (r : ℂ), 0, 0, 0]
        have hζ_lim_mem : ζ_lim ∈ ForwardTubeSet 1 := by
          intro j; fin_cases j
          have him : imVec4 (ζ_lim 0) = ![r, 0, 0, 0] := by
            ext μ; fin_cases μ <;> simp [ζ_lim, imVec4]
          rw [him]
          exact ⟨by simp [hr_pos], by simp [minkowskiSq4]; positivity⟩
        have hT_contAt : ContinuousAt K.tubeFn ζ_lim :=
          K.tubeFn_differentiableOn.continuousOn.continuousAt
            ((isOpen_forwardTubeSet 1).mem_nhds hζ_lim_mem)
        let γ_ε : ℝ → (Fin 1 → Fin 4 → ℂ) := fun ε ↦
          fun _ ↦ ![(-( -(ε * (v 0 / r))) : ℂ) + Complex.I * (r : ℂ),
            (-(ε * (s_v / r)) : ℂ), 0, 0]
        have hγ_cont : Continuous γ_ε := by
          refine continuous_pi fun _ ↦ continuous_pi fun μ ↦ ?_
          fin_cases μ <;> dsimp [γ_ε] <;> fun_prop
        have hγ_zero : γ_ε 0 = ζ_lim := by
          ext j μ; fin_cases j; fin_cases μ <;> simp [γ_ε, ζ_lim]
        have htend0 : Filter.Tendsto (fun ε : ℝ ↦ F x * K.tubeFn (γ_ε ε))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (limFn x)) := by
          have hT_contAt0 : ContinuousAt K.tubeFn (γ_ε 0) := hγ_zero.symm ▸ hT_contAt
          have hc := ((hT_contAt0.comp hγ_cont.continuousAt).tendsto.const_mul (F x)).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          dsimp only [Function.comp_apply] at hc
          rwa [hγ_zero] at hc
        refine htend0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        congr 1
        have hbhw := tubeFn1_spacelike_bhw K.tubeFn_differentiableOn hT_lorentz hv_sp hε
        dsimp only at hbhw
        have hr_v : Real.sqrt (-minkowskiSq4 v) = r := by rw [hv_sq]
        rw [hr_v] at hbhw
        have hγ_eq : γ_ε ε = fun _ ↦
            ![-↑(-(ε * (v 0 / r))) + Complex.I * ↑r, -↑(ε * (s_v / r)), 0, 0] := by
          ext j μ; fin_cases j; fin_cases μ <;> simp [γ_ε]
        have hv_eq : (fun (_ : Fin 1) (μ : Fin 4) ↦
              ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₀ μ : ℝ) : ℂ)) =
            (fun (_ : Fin 1) (μ : Fin 4) ↦
              ((v μ : ℝ) : ℂ) + Complex.I * ((ε * (![1, 0, 0, 0] : Spacetime4) μ : ℝ) : ℂ)) := by
          ext j μ; fin_cases j; simp [v, η₀]
        rw [hγ_eq, hv_eq]
        exact hbhw.symm
  have htend_pos : Filter.Tendsto
      (fun ε : ℝ ↦ ∫ x : SpacetimeN 2, F x * K.tubeFn (minkowskiTubeDiff 1 η₀ ε x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x : SpacetimeN 2, limFn x)) :=
    (htend_sgn 1 (by norm_num)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε _
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      congr 2; ext j μ; fin_cases j; simp [minkowskiTubeDiff])
  have htend_neg : Filter.Tendsto
      (fun ε : ℝ ↦ ∫ x : SpacetimeN 2, F_sw x * K.tubeFn (minkowskiTubeDiff 1 η₀ ε x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x : SpacetimeN 2, limFn x)) :=
    (htend_sgn (-1) (by norm_num)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hL_eq hε]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      congr 2; ext j μ; fin_cases j; simp)
  exact (tendsto_nhds_unique hL htend_neg).trans (tendsto_nhds_unique htend_pos hR)

/-- Relativistic mass-shell dispersion `ω(k) = √(Δ² + k₀² + k₁² + k₂²)` (`0 < Δ`). -/
def omegaDispersion (Δ : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (Δ ^ 2 + (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2)

lemma omegaDispersion_ge {Δ : ℝ} (hΔ : 0 < Δ) (k : Fin 3 → ℝ) :
    Δ ≤ omegaDispersion Δ k := by
  unfold omegaDispersion
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)])

lemma omegaDispersion_pos {Δ : ℝ} (hΔ : 0 < Δ) (k : Fin 3 → ℝ) :
    0 < omegaDispersion Δ k :=
  lt_of_lt_of_le hΔ (omegaDispersion_ge hΔ k)

lemma continuous_omegaDispersion (Δ : ℝ) : Continuous (omegaDispersion Δ) := by
  unfold omegaDispersion
  fun_prop

/-- Positive mass-shell embedding `k ↦ fun _ ↦ ![ω(k), k₀, k₁, k₂]` into `SpacetimeN 1`. -/
def massShellEmbed (Δ : ℝ) (k : Fin 3 → ℝ) : SpacetimeN 1 :=
  fun _ ↦ ![omegaDispersion Δ k, k 0, k 1, k 2]

lemma continuous_massShellEmbed (Δ : ℝ) : Continuous (massShellEmbed Δ) := by
  refine continuous_pi fun _ ↦ continuous_pi fun μ ↦ ?_
  fin_cases μ <;> dsimp [massShellEmbed]
  · exact continuous_omegaDispersion Δ
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2

lemma norm_le_massShellEmbed (Δ : ℝ) (k : Fin 3 → ℝ) :
    ‖k‖ ≤ ‖massShellEmbed Δ k‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have h1 : ‖massShellEmbed Δ k 0 i.succ‖ ≤ ‖massShellEmbed Δ k 0‖ :=
    norm_le_pi_norm (massShellEmbed Δ k 0) i.succ
  have h2 : ‖massShellEmbed Δ k 0‖ ≤ ‖massShellEmbed Δ k‖ :=
    norm_le_pi_norm (massShellEmbed Δ k) 0
  have hval : massShellEmbed Δ k 0 i.succ = k i := by
    fin_cases i <;> rfl
  exact hval ▸ h1.trans h2

lemma massShellEmbed_mem_cone {Δ : ℝ} (hΔ : 0 < Δ) (k : Fin 3 → ℝ) (j : Fin 1) :
    massShellEmbed Δ k j ∈ ClosedForwardCone4D := by
  fin_cases j
  refine ⟨(omegaDispersion_pos hΔ k).le, ?_⟩
  unfold minkowskiSq4 massShellEmbed
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  have hsq : (omegaDispersion Δ k) ^ 2 = Δ ^ 2 + (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  linarith [sq_nonneg Δ]

/-- Nonnegative mass-shell density `(2 * ω(k))⁻¹ : NNReal`. -/
def klDensityNN (Δ : ℝ) (k : Fin 3 → ℝ) : NNReal :=
  ⟨(2 * omegaDispersion Δ k)⁻¹, inv_nonneg.mpr (mul_nonneg zero_le_two (Real.sqrt_nonneg _))⟩

lemma measurable_klDensityNN (Δ : ℝ) : Measurable (klDensityNN Δ) :=
  Measurable.subtype_mk ((measurable_const.mul (continuous_omegaDispersion Δ).measurable).inv)

lemma klDensityNN_le_inv_two_mul {Δ : ℝ} (hΔ : 0 < Δ) (k : Fin 3 → ℝ) :
    (klDensityNN Δ k : ℝ) ≤ (2 * Δ)⁻¹ := by
  change (2 * omegaDispersion Δ k)⁻¹ ≤ (2 * Δ)⁻¹
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (omegaDispersion_ge hΔ k) zero_le_two)

/-- Weighted 3-momentum base measure `d³k / (2 ω(k))` on `Fin 3 → ℝ`. -/
def klBaseMeasure (Δ : ℝ) : Measure (Fin 3 → ℝ) :=
  (volume : Measure (Fin 3 → ℝ)).withDensity (fun k ↦ (klDensityNN Δ k : ENNReal))

/-- Pushforward mass-shell measure on `SpacetimeN 1`. -/
def klMeasure (Δ : ℝ) : Measure (SpacetimeN 1) :=
  Measure.map (massShellEmbed Δ) (klBaseMeasure Δ)

lemma klMeasure_sigmaFinite {Δ : ℝ} (hΔ : 0 < Δ) : SigmaFinite (klMeasure Δ) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ Metric.closedBall (0 : SpacetimeN 1) (n : ℝ)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ ?_
    spanning := ?_ }⟩⟩
  · rw [klMeasure, Measure.map_apply (continuous_massShellEmbed Δ).measurable
      Metric.isClosed_closedBall.measurableSet]
    have hsub : massShellEmbed Δ ⁻¹' Metric.closedBall (0 : SpacetimeN 1) (n : ℝ) ⊆
        Metric.closedBall (0 : Fin 3 → ℝ) (n : ℝ) := by
      intro k hk
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hk ⊢
      exact (norm_le_massShellEmbed Δ k).trans hk
    have hle1 : klBaseMeasure Δ (massShellEmbed Δ ⁻¹' Metric.closedBall 0 (n : ℝ)) ≤
        klBaseMeasure Δ (Metric.closedBall 0 (n : ℝ)) :=
      measure_mono hsub
    have hle2 : klBaseMeasure Δ (Metric.closedBall (0 : Fin 3 → ℝ) (n : ℝ)) ≤
        ENNReal.ofReal ((2 * Δ)⁻¹) * volume (Metric.closedBall (0 : Fin 3 → ℝ) (n : ℝ)) := by
      rw [klBaseMeasure, withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
      calc ∫⁻ k in Metric.closedBall (0 : Fin 3 → ℝ) (n : ℝ), (klDensityNN Δ k : ENNReal)
          ≤ ∫⁻ _k in Metric.closedBall (0 : Fin 3 → ℝ) (n : ℝ), ENNReal.ofReal ((2 * Δ)⁻¹) := by
            refine lintegral_mono fun k ↦ ?_
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (klDensityNN_le_inv_two_mul hΔ k)
        _ = ENNReal.ofReal ((2 * Δ)⁻¹) * volume (Metric.closedBall (0 : Fin 3 → ℝ) (n : ℝ)) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (hle1.trans hle2)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (isCompact_closedBall (0 : Fin 3 → ℝ) (n : ℝ)).measure_lt_top)
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Metric.mem_closedBall, dist_zero_right]
    exact exists_nat_ge ‖p‖

lemma klMeasure_hasTemperateGrowth {Δ : ℝ} (hΔ : 0 < Δ) :
    (klMeasure Δ).HasTemperateGrowth := by
  let L3 : ℕ := (volume : Measure (Fin 3 → ℝ)).integrablePower
  refine ⟨⟨L3, ?_⟩⟩
  rw [klMeasure, integrable_map_measure
    (by
      have hc : Continuous (fun p : SpacetimeN 1 ↦ (1 + ‖p‖) ^ (-(L3 : ℝ))) :=
        Continuous.rpow (continuous_const.add continuous_norm) continuous_const
          (fun p ↦ Or.inl (by positivity))
      exact hc.aestronglyMeasurable)
    (continuous_massShellEmbed Δ).aemeasurable]
  rw [klBaseMeasure, integrable_withDensity_iff_integrable_coe_smul (measurable_klDensityNN Δ)]
  have hdom : Integrable (fun k : Fin 3 → ℝ ↦ (2 * Δ)⁻¹ * (1 + ‖k‖) ^ (-(L3 : ℝ))) volume :=
    (Measure.integrable_pow_neg_integrablePower (volume : Measure (Fin 3 → ℝ))).const_mul ((2 * Δ)⁻¹)
  have hmeas : AEStronglyMeasurable
      (fun k : Fin 3 → ℝ ↦ (klDensityNN Δ k : ℝ) • (1 + ‖massShellEmbed Δ k‖) ^ (-(L3 : ℝ)))
      volume := by
    have hc1 : Continuous (fun k : Fin 3 → ℝ ↦ (2 * omegaDispersion Δ k)⁻¹) :=
      (continuous_const.mul (continuous_omegaDispersion Δ)).inv₀
        (fun k ↦ mul_ne_zero two_ne_zero (omegaDispersion_pos hΔ k).ne')
    have hc2 : Continuous (fun k : Fin 3 → ℝ ↦ (1 + ‖massShellEmbed Δ k‖) ^ (-(L3 : ℝ))) :=
      Continuous.rpow (continuous_const.add (continuous_norm.comp (continuous_massShellEmbed Δ)))
        continuous_const (fun k ↦ Or.inl (by positivity))
    exact (hc1.smul hc2).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun k ↦ ?_)
  have hr_nn : 0 ≤ (1 + ‖massShellEmbed Δ k‖) ^ (-(L3 : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  have hd_nn : 0 ≤ (klDensityNN Δ k : ℝ) := (klDensityNN Δ k).2
  dsimp only [Function.comp_apply]
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hd_nn hr_nn)]
  have hr_le : (1 + ‖massShellEmbed Δ k‖) ^ (-(L3 : ℝ)) ≤ (1 + ‖k‖) ^ (-(L3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [norm_le_massShellEmbed Δ k]) (neg_nonpos.mpr (Nat.cast_nonneg L3))
  exact mul_le_mul (klDensityNN_le_inv_two_mul hΔ k) hr_le hr_nn (by positivity)

/-- Genuine 4D massive relativistic Källén–Lehmann cone kernel (`0 < Δ`). -/
def klConeKernel (Δ : ℝ) (hΔ : 0 < Δ) : TemperedConeKernel4D 1 where
  μ := klMeasure Δ
  hSigma := klMeasure_sigmaFinite hΔ
  hTemperate := klMeasure_hasTemperateGrowth hΔ
  hCone := by
    have hset : MeasurableSet {p : SpacetimeN 1 | ∀ j : Fin 1, p j ∈ ClosedForwardCone4D} := by
      have heq : {p : SpacetimeN 1 | ∀ j : Fin 1, p j ∈ ClosedForwardCone4D} =
          {p : SpacetimeN 1 | 0 ≤ p 0 0 ∧ 0 ≤ minkowskiSq4 (p 0)} := by
        ext p; simp [Fin.forall_fin_one, ClosedForwardCone4D]
      rw [heq]
      have hc0 : Continuous (fun p : SpacetimeN 1 ↦ p 0 0) := by fun_prop
      have hc1 : Continuous (fun p : SpacetimeN 1 ↦ minkowskiSq4 (p 0)) :=
        continuous_minkowskiSq4.comp (continuous_apply 0)
      exact ((isClosed_le continuous_const hc0).inter (isClosed_le continuous_const hc1)).measurableSet
    rw [klMeasure, ae_map_iff (continuous_massShellEmbed Δ).aemeasurable hset]
    exact Filter.Eventually.of_forall (massShellEmbed_mem_cone hΔ)

lemma klConeKernel_tubeFn_eq {Δ : ℝ} (hΔ : 0 < Δ)
    {ζ : Fin 1 → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet 1) :
    (klConeKernel Δ hΔ).tubeFn ζ =
      ∫ k : Fin 3 → ℝ, ((2 * omegaDispersion Δ k)⁻¹ : ℝ) •
        Complex.exp (tubePhaseCLM 1 (massShellEmbed Δ k) ζ) := by
  have hint := (klConeKernel Δ hΔ).integrable_tubeExp hζ
  have hmeas_exp : AEStronglyMeasurable
      (fun p : SpacetimeN 1 ↦ Complex.exp (tubePhaseCLM 1 p ζ)) (klMeasure Δ) := hint.1
  unfold TemperedConeKernel4D.tubeFn klConeKernel
  dsimp only
  rw [klMeasure, integral_map (continuous_massShellEmbed Δ).aemeasurable hmeas_exp,
    klBaseMeasure, integral_withDensity_eq_integral_smul (measurable_klDensityNN Δ)]
  rfl

lemma klConeKernel_integrable_k {Δ : ℝ} (hΔ : 0 < Δ)
    {ζ : Fin 1 → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet 1) :
    Integrable (fun k : Fin 3 → ℝ ↦ ((2 * omegaDispersion Δ k)⁻¹ : ℝ) •
      Complex.exp (tubePhaseCLM 1 (massShellEmbed Δ k) ζ)) volume := by
  have hint := (klConeKernel Δ hΔ).integrable_tubeExp hζ
  change Integrable _ (klMeasure Δ) at hint
  rw [klMeasure, integrable_map_measure hint.1 (continuous_massShellEmbed Δ).aemeasurable,
    klBaseMeasure, integrable_withDensity_iff_integrable_smul (measurable_klDensityNN Δ)] at hint
  exact hint

/-- Continuous linear equivalence on `Fin 3 → ℝ` induced by `R ∈ SO(3)`. -/
private def so3Equiv3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) where
  toFun k := Matrix.mulVec R.1 k
  map_add' u v := Matrix.mulVec_add R.1 u v
  map_smul' c v := by simp [Matrix.mulVec_smul]
  invFun k := Matrix.mulVec R.1.transpose k
  left_inv k := by
    dsimp only
    have horth : R.1.transpose * R.1 = 1 := by
      have hstar : star R.1 = R.1.transpose := by ext i j; simp
      exact hstar ▸ (Unitary.mem_iff.mp R.2.1).1
    rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
  right_inv k := by
    dsimp only
    have horth : R.1 * R.1.transpose = 1 := so3_mul_transpose R
    rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    change Continuous (fun k : Fin 3 → ℝ ↦ ∑ j : Fin 3, R.1 i j * k j)
    fun_prop
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    change Continuous (fun k : Fin 3 → ℝ ↦ ∑ j : Fin 3, R.1.transpose i j * k j)
    fun_prop

private lemma so3Equiv3_normSq (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : Fin 3 → ℝ) :
    (so3Equiv3 R k 0) ^ 2 + (so3Equiv3 R k 1) ^ 2 + (so3Equiv3 R k 2) ^ 2 =
      (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 := by
  have horth : R.1.transpose * R.1 = 1 := by
    have hstar : star R.1 = R.1.transpose := by ext i j; simp
    exact hstar ▸ (Unitary.mem_iff.mp R.2.1).1
  have hdot : dotProduct (Matrix.mulVec R.1 k) (Matrix.mulVec R.1 k) = dotProduct k k := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]
  simpa [so3Equiv3, dotProduct, Fin.sum_univ_three, sq] using hdot

private lemma measurePreserving_so3Equiv3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (so3Equiv3 R) volume volume := by
  have hdet1 : R.1.det = 1 := R.2.2
  have hdet_ne : R.1.det ≠ 0 := by rw [hdet1]; exact one_ne_zero
  have habs : |R.1.det⁻¹| = 1 := by rw [hdet1, inv_one, abs_one]
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
  rw [habs, ENNReal.ofReal_one, one_smul] at hmap
  have hfun : (so3Equiv3 R : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = ⇑(Matrix.toLin' R.1) := by
    funext k
    rw [Matrix.toLin'_apply]
    rfl
  rw [hfun]
  exact ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, hmap⟩

/-- 1D relativistic boost bijection `k₀ ↦ k₀ cosh χ + √(M² + k₀²) sinh χ` (`0 < M`). -/
private def boost1dMap (M χ k₀ : ℝ) : ℝ :=
  k₀ * Real.cosh χ + Real.sqrt (M ^ 2 + k₀ ^ 2) * Real.sinh χ

private lemma boost1dMap_omega {M : ℝ} (hM : 0 < M) (χ k₀ : ℝ) :
    Real.sqrt (M ^ 2 + (boost1dMap M χ k₀) ^ 2) =
      k₀ * Real.sinh χ + Real.sqrt (M ^ 2 + k₀ ^ 2) * Real.cosh χ := by
  let ω : ℝ := Real.sqrt (M ^ 2 + k₀ ^ 2)
  have hω_sq : ω ^ 2 = M ^ 2 + k₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hid := Real.cosh_sq_sub_sinh_sq χ
  have hsq_eq : M ^ 2 + (boost1dMap M χ k₀) ^ 2 =
      (k₀ * Real.sinh χ + ω * Real.cosh χ) ^ 2 := by
    dsimp [boost1dMap, ω] at hω_sq ⊢
    calc M ^ 2 + (k₀ * Real.cosh χ + ω * Real.sinh χ) ^ 2
        = M ^ 2 * ((Real.cosh χ) ^ 2 - (Real.sinh χ) ^ 2) +
            (k₀ * Real.cosh χ + ω * Real.sinh χ) ^ 2 := by rw [hid, mul_one]
      _ = (M ^ 2 + k₀ ^ 2 - ω ^ 2) * (Real.cosh χ) ^ 2 +
            (ω ^ 2 - k₀ ^ 2 - M ^ 2) * (Real.sinh χ) ^ 2 +
            (k₀ * Real.sinh χ + ω * Real.cosh χ) ^ 2 := by ring
      _ = (k₀ * Real.sinh χ + ω * Real.cosh χ) ^ 2 := by
            have h1 : M ^ 2 + k₀ ^ 2 - ω ^ 2 = 0 := by linarith
            have h2 : ω ^ 2 - k₀ ^ 2 - M ^ 2 = 0 := by linarith
            rw [h1, h2]; ring
  have hrhs_pos : 0 < k₀ * Real.sinh χ + ω * Real.cosh χ := by
    have hlt_sq : (k₀ * Real.sinh χ) ^ 2 < (ω * Real.cosh χ) ^ 2 := by
      have hk_lt : k₀ ^ 2 < ω ^ 2 := by nlinarith [hω_sq, sq_pos_of_pos hM]
      have hs_lt : (Real.sinh χ) ^ 2 < (Real.cosh χ) ^ 2 := by linarith [hid]
      have h1 : k₀ ^ 2 * (Real.sinh χ) ^ 2 ≤ k₀ ^ 2 * (Real.cosh χ) ^ 2 :=
        mul_le_mul_of_nonneg_left hs_lt.le (sq_nonneg k₀)
      have h2 : k₀ ^ 2 * (Real.cosh χ) ^ 2 < ω ^ 2 * (Real.cosh χ) ^ 2 :=
        mul_lt_mul_of_pos_right hk_lt (sq_pos_of_pos (Real.cosh_pos χ))
      nlinarith
    have habs := sq_lt_sq.mp hlt_sq
    rw [abs_of_pos (mul_pos hω_pos (Real.cosh_pos χ))] at habs
    linarith [neg_le_abs (k₀ * Real.sinh χ)]
  rw [hsq_eq, Real.sqrt_sq hrhs_pos.le]

private lemma boost1dMap_neg_cancel {M : ℝ} (hM : 0 < M) (χ k₀ : ℝ) :
    boost1dMap M (-χ) (boost1dMap M χ k₀) = k₀ := by
  have hom := boost1dMap_omega hM χ k₀
  dsimp [boost1dMap] at hom ⊢
  rw [hom, Real.cosh_neg, Real.sinh_neg]
  have hid := Real.cosh_sq_sub_sinh_sq χ
  calc (k₀ * Real.cosh χ + Real.sqrt (M ^ 2 + k₀ ^ 2) * Real.sinh χ) * Real.cosh χ +
        (k₀ * Real.sinh χ + Real.sqrt (M ^ 2 + k₀ ^ 2) * Real.cosh χ) * -Real.sinh χ
      = k₀ * ((Real.cosh χ) ^ 2 - (Real.sinh χ) ^ 2) := by ring
    _ = k₀ := by rw [hid, mul_one]

private lemma boost1dMap_hasDerivAt {M : ℝ} (hM : 0 < M) (χ k₀ : ℝ) :
    HasDerivAt (boost1dMap M χ)
      (Real.sqrt (M ^ 2 + (boost1dMap M χ k₀) ^ 2) / Real.sqrt (M ^ 2 + k₀ ^ 2)) k₀ := by
  have hpos : M ^ 2 + k₀ ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ M ^ 2 + t ^ 2) (2 * k₀) k₀ := by
    simpa using ((hasDerivAt_pow 2 k₀).const_add (M ^ 2))
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (M ^ 2 + t ^ 2))
      ((2 * k₀) / (2 * Real.sqrt (M ^ 2 + k₀ ^ 2))) k₀ :=
    hsq.sqrt hpos
  have htot : HasDerivAt (boost1dMap M χ)
      (1 * Real.cosh χ + ((2 * k₀) / (2 * Real.sqrt (M ^ 2 + k₀ ^ 2))) * Real.sinh χ) k₀ :=
    ((hasDerivAt_id k₀).mul_const (Real.cosh χ)).add (hsqrt.mul_const (Real.sinh χ))
  refine htot.congr_deriv ?_
  rw [boost1dMap_omega hM χ k₀]
  have hsqrt_ne : Real.sqrt (M ^ 2 + k₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt_ne]
  ring

private lemma lorentzTubeAct_blockSO3_zero (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (w : Fin 1 → Fin 4 → ℂ) :
    lorentzTubeAct 1 (blockSO3Lorentz R) w 0 0 = w 0 0 := by
  unfold lorentzTubeAct blockSO3Lorentz
  dsimp only
  rw [Fin.sum_univ_succ, blockSO3Mat_zero_zero]
  simp only [blockSO3Mat_zero_succ, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
    add_zero, Complex.ofReal_one, one_mul]

private lemma lorentzTubeAct_blockSO3_succ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (w : Fin 1 → Fin 4 → ℂ) (i : Fin 3) :
    lorentzTubeAct 1 (blockSO3Lorentz R) w 0 i.succ =
      (R.1 i 0 : ℂ) * w 0 1 + (R.1 i 1 : ℂ) * w 0 2 + (R.1 i 2 : ℂ) * w 0 3 := by
  unfold lorentzTubeAct blockSO3Lorentz
  dsimp only
  rw [Fin.sum_univ_succ, blockSO3Mat_succ_zero]
  simp only [blockSO3Mat_succ_succ, Fin.sum_univ_three]
  push_cast
  ring

/-- `ProperOrthochronousLorentz4` invariance of `(klConeKernel Δ hΔ).tubeFn` on `ForwardTubeSet 1`. -/
theorem klConeKernel_tubeFn_lorentz {Δ : ℝ} (hΔ : 0 < Δ)
    (Λ : ProperOrthochronousLorentz4) {ζ : Fin 1 → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet 1) :
    (klConeKernel Δ hΔ).tubeFn (lorentzTubeAct 1 Λ ζ) = (klConeKernel Δ hΔ).tubeFn ζ := by
  have hSO3 : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      {w : Fin 1 → Fin 4 → ℂ} (hw : w ∈ ForwardTubeSet 1),
      (klConeKernel Δ hΔ).tubeFn (lorentzTubeAct 1 (blockSO3Lorentz R) w) =
        (klConeKernel Δ hΔ).tubeFn w := by
    intro R w hw
    have hw' : lorentzTubeAct 1 (blockSO3Lorentz R) w ∈ ForwardTubeSet 1 :=
      lorentzTubeAct_mem_forwardTubeSet 1 (blockSO3Lorentz R) hw
    rw [klConeKernel_tubeFn_eq hΔ hw', klConeKernel_tubeFn_eq hΔ hw]
    have hmp := measurePreserving_so3Equiv3 R
    rw [← MeasurePreserving.integral_comp'
      (f := (so3Equiv3 R).toHomeomorph.toMeasurableEquiv) hmp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    have homega : omegaDispersion Δ (so3Equiv3 R k) = omegaDispersion Δ k := by
      unfold omegaDispersion
      congr 1
      linarith [so3Equiv3_normSq R k]
    have hphase : tubePhaseCLM 1 (massShellEmbed Δ (so3Equiv3 R k))
        (lorentzTubeAct 1 (blockSO3Lorentz R) w) =
        tubePhaseCLM 1 (massShellEmbed Δ k) w := by
      have horth : R.1.transpose * R.1 = 1 := by
        have hstar : star R.1 = R.1.transpose := by ext i j; simp
        exact hstar ▸ (Unitary.mem_iff.mp R.2.1).1
      have hentry : ∀ i j : Fin 3,
          R.1 0 i * R.1 0 j + R.1 1 i * R.1 1 j + R.1 2 i * R.1 2 j =
            if i = j then 1 else 0 := by
        intro i j
        have h := congrFun (congrFun horth i) j
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.one_apply] using h
      have h00 := hentry 0 0; have h01 := hentry 0 1; have h02 := hentry 0 2
      have h10 := hentry 1 0; have h11 := hentry 1 1; have h12 := hentry 1 2
      have h20 := hentry 2 0; have h21 := hentry 2 1; have h22 := hentry 2 2
      simp only [↓reduceIte, (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
        (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
        (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)] at h00 h01 h02 h10 h11 h12 h20 h21 h22
      have hsk : ∀ i : Fin 3,
          so3Equiv3 R k i = R.1 i 0 * k 0 + R.1 i 1 * k 1 + R.1 i 2 * k 2 := fun i ↦ by
        simp [so3Equiv3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change Complex.I * ∑ j : Fin 1,
          complexMinkowskiInner4 (massShellEmbed Δ (so3Equiv3 R k) j)
            (lorentzTubeAct 1 (blockSO3Lorentz R) w j) =
        Complex.I * ∑ j : Fin 1, complexMinkowskiInner4 (massShellEmbed Δ k j) (w j)
      simp only [Fin.sum_univ_one]
      congr 1
      unfold complexMinkowskiInner4 massShellEmbed
      simp only [Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      rw [homega, hsk 0, hsk 1, hsk 2, lorentzTubeAct_blockSO3_zero,
        show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
        show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
        show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
        lorentzTubeAct_blockSO3_succ, lorentzTubeAct_blockSO3_succ, lorentzTubeAct_blockSO3_succ]
      have hc00 : ((R.1 0 0 : ℂ) * R.1 0 0 + R.1 1 0 * R.1 1 0 + R.1 2 0 * R.1 2 0) = 1 := by
        exact_mod_cast h00
      have hc01 : ((R.1 0 0 : ℂ) * R.1 0 1 + R.1 1 0 * R.1 1 1 + R.1 2 0 * R.1 2 1) = 0 := by
        exact_mod_cast h01
      have hc02 : ((R.1 0 0 : ℂ) * R.1 0 2 + R.1 1 0 * R.1 1 2 + R.1 2 0 * R.1 2 2) = 0 := by
        exact_mod_cast h02
      have hc11 : ((R.1 0 1 : ℂ) * R.1 0 1 + R.1 1 1 * R.1 1 1 + R.1 2 1 * R.1 2 1) = 1 := by
        exact_mod_cast h11
      have hc12 : ((R.1 0 1 : ℂ) * R.1 0 2 + R.1 1 1 * R.1 1 2 + R.1 2 1 * R.1 2 2) = 0 := by
        exact_mod_cast h12
      have hc22 : ((R.1 0 2 : ℂ) * R.1 0 2 + R.1 1 2 * R.1 1 2 + R.1 2 2 * R.1 2 2) = 1 := by
        exact_mod_cast h22
      push_cast
      linear_combination
        -(k 0 : ℂ) * w 0 1 * hc00 - (k 1 : ℂ) * w 0 2 * hc11 - (k 2 : ℂ) * w 0 3 * hc22 -
        ((k 0 : ℂ) * w 0 2 + (k 1 : ℂ) * w 0 1) * hc01 -
        ((k 0 : ℂ) * w 0 3 + (k 2 : ℂ) * w 0 1) * hc02 -
        ((k 1 : ℂ) * w 0 3 + (k 2 : ℂ) * w 0 2) * hc12
    change ((2 * omegaDispersion Δ (so3Equiv3 R k))⁻¹ : ℝ) •
      Complex.exp (tubePhaseCLM 1 (massShellEmbed Δ (so3Equiv3 R k))
        (lorentzTubeAct 1 (blockSO3Lorentz R) w)) = _
    rw [homega, hphase]
  have hBoost : ∀ (χ : ℝ) {w : Fin 1 → Fin 4 → ℂ} (hw : w ∈ ForwardTubeSet 1),
      (klConeKernel Δ hΔ).tubeFn (lorentzTubeAct 1 (boost01 χ) w) =
        (klConeKernel Δ hΔ).tubeFn w := by
    intro χ w hw
    have hw' : lorentzTubeAct 1 (boost01 χ) w ∈ ForwardTubeSet 1 :=
      lorentzTubeAct_mem_forwardTubeSet 1 (boost01 χ) hw
    rw [klConeKernel_tubeFn_eq hΔ hw', klConeKernel_tubeFn_eq hΔ hw]
    let splitEq : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
    have hmp : MeasurePreserving splitEq (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
    have hint_L : Integrable (fun q : ℝ × (Fin 2 → ℝ) ↦
        ((2 * omegaDispersion Δ (splitEq q))⁻¹ : ℝ) •
          Complex.exp (tubePhaseCLM 1 (massShellEmbed Δ (splitEq q))
            (lorentzTubeAct 1 (boost01 χ) w))) (volume.prod volume) :=
      (hmp.integrable_comp_emb splitEq.measurableEmbedding).mpr
        (klConeKernel_integrable_k hΔ hw')
    have hint_R : Integrable (fun q : ℝ × (Fin 2 → ℝ) ↦
        ((2 * omegaDispersion Δ (splitEq q))⁻¹ : ℝ) •
          Complex.exp (tubePhaseCLM 1 (massShellEmbed Δ (splitEq q)) w)) (volume.prod volume) :=
      (hmp.integrable_comp_emb splitEq.measurableEmbedding).mpr
        (klConeKernel_integrable_k hΔ hw)
    rw [← hmp.integral_comp', ← hmp.integral_comp',
      MeasureTheory.integral_prod_symm _ hint_L,
      MeasureTheory.integral_prod_symm _ hint_R]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k_perp ↦ ?_)
    let M : ℝ := Real.sqrt (Δ ^ 2 + (k_perp 0) ^ 2 + (k_perp 1) ^ 2)
    have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
    have hM_sq : M ^ 2 = Δ ^ 2 + (k_perp 0) ^ 2 + (k_perp 1) ^ 2 := Real.sq_sqrt (by positivity)
    have homega_cons : ∀ t : ℝ, omegaDispersion Δ (splitEq (t, k_perp)) = Real.sqrt (M ^ 2 + t ^ 2) := by
      intro t
      unfold omegaDispersion
      congr 1
      have hs0 : splitEq (t, k_perp) 0 = t := rfl
      have hs1 : splitEq (t, k_perp) 1 = k_perp 0 := rfl
      have hs2 : splitEq (t, k_perp) 2 = k_perp 1 := rfl
      rw [hs0, hs1, hs2, hM_sq]
      ring
    let g_slice : ℝ → ℂ := fun u ↦
      ((2 * Real.sqrt (M ^ 2 + u ^ 2))⁻¹ : ℝ) •
        Complex.exp (tubePhaseCLM 1 (massShellEmbed Δ (splitEq (u, k_perp))) w)
    have himg : boost1dMap M (-χ) '' (Set.univ : Set ℝ) = Set.univ := by
      ext u
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨boost1dMap M χ u, boost1dMap_neg_cancel hM_pos χ u⟩
    have hinj : Set.InjOn (boost1dMap M (-χ)) Set.univ := by
      intro t₁ _ t₂ _ heq
      have h1 := congrArg (boost1dMap M χ) heq
      have hc1 := boost1dMap_neg_cancel hM_pos (-χ) t₁
      have hc2 := boost1dMap_neg_cancel hM_pos (-χ) t₂
      rw [neg_neg] at hc1 hc2
      rwa [hc1, hc2] at h1
    have hjac := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun t _ ↦ (boost1dMap_hasDerivAt hM_pos (-χ) t).hasDerivWithinAt) hinj g_slice
    rw [himg, Measure.restrict_univ] at hjac
    have hrhs_eq : (∫ u : ℝ,
        ((2 * omegaDispersion Δ (splitEq (u, k_perp)))⁻¹ : ℝ) •
          Complex.exp (tubePhaseCLM 1 (massShellEmbed Δ (splitEq (u, k_perp))) w)) =
        ∫ u : ℝ, g_slice u := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp [g_slice]
      rw [homega_cons u]
    dsimp only
    rw [hrhs_eq, hjac]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    let u : ℝ := boost1dMap M (-χ) t
    have hderiv_pos : 0 < Real.sqrt (M ^ 2 + u ^ 2) / Real.sqrt (M ^ 2 + t ^ 2) :=
      div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
    dsimp [g_slice]
    rw [abs_of_pos hderiv_pos]
    have hscal : (Real.sqrt (M ^ 2 + u ^ 2) / Real.sqrt (M ^ 2 + t ^ 2)) *
        (2 * Real.sqrt (M ^ 2 + u ^ 2))⁻¹ =
        (2 * omegaDispersion Δ (splitEq (t, k_perp)))⁻¹ := by
      rw [homega_cons t]
      have hu_ne : Real.sqrt (M ^ 2 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have ht_ne : Real.sqrt (M ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hu_ne, ht_ne]
    rw [← mul_assoc, ← Complex.ofReal_mul, hscal]
    congr 2
    change Complex.I * ∑ j : Fin 1,
        complexMinkowskiInner4 (massShellEmbed Δ (splitEq (t, k_perp)) j)
          (lorentzTubeAct 1 (boost01 χ) w j) =
      Complex.I * ∑ j : Fin 1,
        complexMinkowskiInner4 (massShellEmbed Δ (splitEq (u, k_perp)) j) (w j)
    simp only [Fin.sum_univ_one]
    congr 1
    unfold complexMinkowskiInner4 massShellEmbed lorentzTubeAct boost01
    have hu_om : omegaDispersion Δ (splitEq (u, k_perp)) =
        t * Real.sinh (-χ) + Real.sqrt (M ^ 2 + t ^ 2) * Real.cosh (-χ) := by
      rw [homega_cons u]
      exact boost1dMap_omega hM_pos (-χ) t
    have ht_om := homega_cons t
    have hs0_t : splitEq (t, k_perp) 0 = t := rfl
    have hs1_t : splitEq (t, k_perp) 1 = k_perp 0 := rfl
    have hs2_t : splitEq (t, k_perp) 2 = k_perp 1 := rfl
    have hs0_u : splitEq (u, k_perp) 0 = u := rfl
    have hs1_u : splitEq (u, k_perp) 1 = k_perp 0 := rfl
    have hs2_u : splitEq (u, k_perp) 2 = k_perp 1 := rfl
    dsimp [boost01Mat]
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
      ht_om, hu_om, hs0_t, hs1_t, hs2_t, hs0_u, hs1_u, hs2_u]
    dsimp [u, boost1dMap]
    rw [Real.cosh_neg, Real.sinh_neg]
    push_cast
    ring
  obtain ⟨R₁, R₂, χ, _, _, hCartan⟩ := properOrthochronousLorentz4_eq_so3_boost01_so3 Λ
  rw [hCartan, lorentzTubeAct_mul, lorentzTubeAct_mul]
  have h1 := hSO3 R₁
    (lorentzTubeAct_mem_forwardTubeSet 1 (boost01 χ)
      (lorentzTubeAct_mem_forwardTubeSet 1 (blockSO3Lorentz R₂) hζ))
  have h2 := hBoost χ (lorentzTubeAct_mem_forwardTubeSet 1 (blockSO3Lorentz R₂) hζ)
  have h3 := hSO3 R₂ hζ
  exact (h1.trans h2).trans h3

/-- Euclidean 2-point Källén–Lehmann kernel `E_Δ(v) = tubeFn(i |v|_E, 0, 0, 0)`. -/
def klEuclidKernel (Δ : ℝ) (hΔ : 0 < Δ) (v : Spacetime4) : ℂ :=
  (klConeKernel Δ hΔ).tubeFn
    (fun _ ↦ ![Complex.I * ((Real.sqrt (euclidNormSq4 v) : ℝ) : ℂ), 0, 0, 0])

/-- Pointwise Wick identity: for any `x : SpacetimeN 2` with `0 < x 1 0 - x 0 0`,
    `(klConeKernel Δ hΔ).tubeFn (wickDiff 1 x) = klEuclidKernel Δ hΔ (x 1 - x 0)`. -/
theorem klConeKernel_wick_eq_euclid {Δ : ℝ} (hΔ : 0 < Δ)
    {x : SpacetimeN 2} (hpos : 0 < x 1 0 - x 0 0) :
    (klConeKernel Δ hΔ).tubeFn (wickDiff 1 x) = klEuclidKernel Δ hΔ (x 1 - x 0) := by
  let v : Spacetime4 := x 1 - x 0
  let τ : ℝ := v 0
  have hτ : 0 < τ := hpos
  let s : ℝ := Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := Real.sq_sqrt (by positivity)
  let r_E : ℝ := Real.sqrt (euclidNormSq4 v)
  have hr_sq : r_E ^ 2 = τ ^ 2 + s ^ 2 := by
    have h1 : r_E ^ 2 = euclidNormSq4 v := Real.sq_sqrt (euclidNormSq4_nonneg v)
    rw [euclidNormSq4_eq] at h1
    dsimp [τ]
    linarith [h1, hs_sq]
  have hr_pos : 0 < r_E := Real.sqrt_pos.mpr (by rw [euclidNormSq4_eq]; dsimp [τ] at hτ; positivity)
  obtain ⟨R, hR⟩ := so3AlignAxis0 ![v 1, v 2, v 3]
  have hwick_mem : wickDiff 1 x ∈ ForwardTubeSet 1 :=
    wickDiff_mem_forwardTubeSet fun j ↦ by fin_cases j; exact hpos
  let ζ_s : Fin 1 → Fin 4 → ℂ := fun _ ↦ wickVec4 τ ![0, s, 0, 0]
  have hR_wick : lorentzTubeAct 1 (blockSO3Lorentz R) (wickDiff 1 x) = ζ_s := by
    ext j μ
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    cases μ using Fin.cases with
    | zero =>
      simp [lorentzTubeAct, blockSO3Lorentz, wickDiff, ζ_s, wickVec4,
        Fin.sum_univ_succ, τ, v]
    | succ i =>
      have hi := congrFun hR i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
      have hrow : lorentzTubeAct 1 (blockSO3Lorentz R) (wickDiff 1 x) 0 i.succ =
          ((R.1 i 0 * v 1 + R.1 i 1 * v 2 + R.1 i 2 * v 3 : ℝ) : ℂ) := by
        rw [lorentzTubeAct_blockSO3_succ]
        simp only [wickDiff, (by decide : (1 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 0),
          (by decide : (3 : Fin 4) ≠ 0), ↓reduceIte, Fin.isValue]
        dsimp [v]
        push_cast; ring
      rw [hrow]
      fin_cases i
      · have hi0 := congrFun hR 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons] at hi0
        simp only [Fin.zero_eta, Fin.isValue, ζ_s, wickVec4, Fin.succ_ne_zero, ↓reduceIte,
          Matrix.cons_val_one, Matrix.head_cons]
        exact_mod_cast hi0
      · have hi1 := congrFun hR 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons] at hi1
        simp only [Fin.mk_one, Fin.isValue, ζ_s, wickVec4, Fin.succ_ne_zero, ↓reduceIte,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero]
        exact_mod_cast hi1
      · have hi2 := congrFun hR 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons] at hi2
        simp only [Fin.reduceFinMk, Fin.isValue, ζ_s, wickVec4, Fin.succ_ne_zero, ↓reduceIte,
          Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero]
        exact_mod_cast hi2
  have hstep1 : (klConeKernel Δ hΔ).tubeFn (wickDiff 1 x) = (klConeKernel Δ hΔ).tubeFn ζ_s := by
    rw [← klConeKernel_tubeFn_lorentz hΔ (blockSO3Lorentz R) hwick_mem, hR_wick]
  rw [hstep1]
  -- Continue `complexBoost01Act 1 z ζ_s` from `ℝ` to `I * arcsin(s / r_E)`.
  have hdiv_lt1 : s / r_E < 1 := (div_lt_one hr_pos).mpr (by
    have hlt : s ^ 2 < r_E ^ 2 := by nlinarith [hr_sq, sq_pos_of_pos hτ]
    have habs := sq_lt_sq.mp hlt
    rwa [abs_of_nonneg hs_nn, abs_of_pos hr_pos] at habs)
  have hdiv_nn : 0 ≤ s / r_E := div_nonneg hs_nn hr_pos.le
  let θ₀ : ℝ := Real.arcsin (s / r_E)
  have hθ₀_nn : 0 ≤ θ₀ := Real.arcsin_nonneg.mpr hdiv_nn
  have hθ₀_lt : θ₀ < Real.pi / 2 := (Real.arcsin_lt_pi_div_two).mpr hdiv_lt1
  have hsin_θ₀ : Real.sin θ₀ = s / r_E :=
    Real.sin_arcsin (by linarith) hdiv_lt1.le
  have hcos_θ₀ : Real.cos θ₀ = τ / r_E := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (s / r_E) ^ 2 = (τ / r_E) ^ 2 := by
      field_simp [hr_pos.ne']
      linarith [hr_sq]
    rw [h1, Real.sqrt_sq (div_nonneg hτ.le hr_pos.le)]
  let δ₁ : ℝ := min ((Real.pi / 2 - θ₀) / 2) (min (Real.pi / 6) (τ / (4 * (τ + s + 1))))
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  let S : Set ℂ := {z : ℂ | -δ₁ < z.im ∧ z.im < θ₀ + δ₁}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hS_conv : Convex ℝ S :=
    (convex_Ioo (-δ₁) (θ₀ + δ₁)).linear_preimage Complex.imCLM.toLinearMap
  have hmem_S : ∀ z ∈ S, complexBoost01Act 1 z ζ_s ∈ ForwardTubeSet 1 := by
    intro z hz j
    fin_cases j
    refine imVec4_complexBoost01Act_wickVec4 (z := z) (τ := τ) (y := ![0, s, 0, 0]) ?_
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    by_cases hneg : z.im < 0
    · have hδ_pi : δ₁ ≤ Real.pi / 6 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_τ : δ₁ ≤ τ / (4 * (τ + s + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos z.im := by
        rw [← Real.cos_neg, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith [hz.1, Real.pi_pos])
      have hsin_gt : -(τ / (4 * (τ + s + 1))) < Real.sin z.im := by
        have h1 : Real.sin (-z.im) ≤ -z.im := Real.sin_le (by linarith)
        rw [Real.sin_neg] at h1
        linarith [hz.1]
      have hs_sin : -(τ / 4) ≤ s * Real.sin z.im := by
        by_cases hs0 : s = 0
        · rw [hs0, zero_mul]; linarith
        · have hs_p : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
          have h1 : -(s * (τ / (4 * (τ + s + 1)))) < s * Real.sin z.im := by
            have := mul_lt_mul_of_pos_left hsin_gt hs_p
            linarith
          have h2 : s * (τ / (4 * (τ + s + 1))) ≤ (τ + s + 1) * (τ / (4 * (τ + s + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h3 : (τ + s + 1) * (τ / (4 * (τ + s + 1))) = τ / 4 := by
            have hne : τ + s + 1 ≠ 0 := by positivity
            field_simp [hne]
          linarith
      nlinarith
    · replace hneg : 0 ≤ z.im := not_lt.mp hneg
      have hδ_top : δ₁ ≤ (Real.pi / 2 - θ₀) / 2 := min_le_left _ _
      have him_lt_pi2 : z.im < Real.pi / 2 := by linarith [hz.2]
      have hcos_pos : 0 < Real.cos z.im :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], him_lt_pi2⟩
      have hsin_nn : 0 ≤ Real.sin z.im :=
        Real.sin_nonneg_of_mem_Icc ⟨hneg, by linarith [Real.pi_pos]⟩
      nlinarith [mul_pos hτ hcos_pos, mul_nonneg hs_nn hsin_nn]
  let f_strip : ℂ → ℂ := fun z ↦
    (klConeKernel Δ hΔ).tubeFn (complexBoost01Act 1 z ζ_s) - (klConeKernel Δ hΔ).tubeFn ζ_s
  have hf_strip : DifferentiableOn ℂ f_strip S :=
    ((klConeKernel Δ hΔ).tubeFn_differentiableOn.comp
      (differentiable_complexBoost01Act 1 ζ_s).differentiableOn hmem_S).sub
      (differentiableOn_const _)
  let z_seq : ℕ → ℂ := fun k ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hz_tend : Tendsto z_seq atTop (𝓝 (0 : ℂ)) := by
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact h2.congr fun k ↦ by simp [z_seq, one_div]
  have hz_ne : ∀ k : ℕ, z_seq k ≠ 0 := by
    intro k h0
    have hre := congrArg Complex.re h0
    simp only [z_seq, Complex.ofReal_re, Complex.zero_re] at hre
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hζ_s_mem : ζ_s ∈ ForwardTubeSet 1 :=
    hR_wick ▸ lorentzTubeAct_mem_forwardTubeSet 1 (blockSO3Lorentz R) hwick_mem
  have hz_zero : ∀ k : ℕ, f_strip (z_seq k) = 0 := by
    intro k
    dsimp [f_strip, z_seq]
    rw [complexBoost01Act_ofReal, klConeKernel_tubeFn_lorentz hΔ _ hζ_s_mem, sub_self]
  have hz0_S : (0 : ℂ) ∈ S := by
    refine ⟨by simp [hδ₁_pos], ?_⟩
    simp; linarith
  have hw_S : Complex.I * (θ₀ : ℂ) ∈ S := by
    have him : (Complex.I * (θ₀ : ℂ)).im = θ₀ := by simp
    refine ⟨?_, ?_⟩ <;> rw [him] <;> linarith
  have hval := eqOn_zero_of_differentiableOn_convex hS_open hS_conv hf_strip
    hz0_S hz_tend hz_ne hz_zero (Complex.I * (θ₀ : ℂ)) hw_S
  dsimp [f_strip] at hval
  rw [(sub_eq_zero.mp hval).symm]
  unfold klEuclidKernel
  congr 1
  have hcI : Complex.cosh (Complex.I * (θ₀ : ℂ)) = (Real.cos θ₀ : ℂ) := by
    rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hsI : Complex.sinh (Complex.I * (θ₀ : ℂ)) = Complex.I * (Real.sin θ₀ : ℂ) := by
    rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin, mul_comm]
  ext j μ
  have hj0 : j = 0 := Subsingleton.elim j 0
  subst hj0
  fin_cases μ
  · simp only [Fin.zero_eta, Fin.isValue, (by decide : (0 : Fin 4) = 0), ↓reduceIte,
      (by decide : (1 : Fin 4) ≠ 0), complexBoost01Act, hcI, hsI, ζ_s, wickVec4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hr_ne : (r_E : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hsq_c : (τ : ℂ) ^ 2 + (s : ℂ) ^ 2 = (r_E : ℂ) ^ 2 := by exact_mod_cast hr_sq.symm
    change (Real.cos θ₀ : ℂ) * (Complex.I * (τ : ℂ)) +
        (Complex.I * (Real.sin θ₀ : ℂ)) * (s : ℂ) = Complex.I * (r_E : ℂ)
    calc (Real.cos θ₀ : ℂ) * (Complex.I * (τ : ℂ)) +
          (Complex.I * (Real.sin θ₀ : ℂ)) * (s : ℂ)
        = Complex.I * (((τ : ℂ) ^ 2 + (s : ℂ) ^ 2) / (r_E : ℂ)) := by
            rw [hcos_θ₀, hsin_θ₀]; push_cast; field_simp [hr_ne]
      _ = Complex.I * (r_E : ℂ) := by
            rw [hsq_c]; field_simp [hr_ne]
  · simp only [Fin.mk_one, Fin.isValue, (by decide : (1 : Fin 4) ≠ 0), (by decide : (1 : Fin 4) = 1),
      (by decide : (0 : Fin 4) = 0), ↓reduceIte, complexBoost01Act, hcI, hsI, ζ_s, wickVec4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hcos_θ₀, hsin_θ₀]
    have hr_ne : (r_E : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    field_simp [hr_ne]
    linear_combination (τ : ℂ) * (s : ℂ) * hI2
  · simp [complexBoost01Act, ζ_s, wickVec4]
  · simp [complexBoost01Act, ζ_s, wickVec4]

lemma klEuclidKernel_integrable_mul {Δ : ℝ} (hΔ : 0 < Δ) (F : OffDiagSchwartzSubmodule 2) :
    Integrable (fun x : SpacetimeN 2 ↦ F.1 x * klEuclidKernel Δ hΔ (x 1 - x 0)) volume := by
  rcases F.2 with ⟨δ, R, hδ, _, hsep⟩
  let sOff : Set (SpacetimeN 2) := {x | δ ^ 2 ≤ euclidNormSq4 (x 1 - x 0)}
  have hsOff_meas : MeasurableSet sOff := by
    have hc : Continuous (fun x : SpacetimeN 2 ↦ euclidNormSq4 (x 1 - x 0)) := by
      unfold euclidNormSq4
      fun_prop
    exact (isClosed_le continuous_const hc).measurableSet
  have hcont_on : ContinuousOn (fun x : SpacetimeN 2 ↦ klEuclidKernel Δ hΔ (x 1 - x 0)) sOff := by
    let emb : SpacetimeN 2 → (Fin 1 → Fin 4 → ℂ) := fun x _ ↦
      ![Complex.I * ((Real.sqrt (euclidNormSq4 (x 1 - x 0)) : ℝ) : ℂ), 0, 0, 0]
    have hemb_cont : Continuous emb := by
      refine continuous_pi fun _ ↦ continuous_pi fun μ ↦ ?_
      fin_cases μ <;> dsimp [emb, euclidNormSq4] <;> fun_prop
    refine (klConeKernel Δ hΔ).tubeFn_differentiableOn.continuousOn.comp hemb_cont.continuousOn ?_
    intro x hx j
    fin_cases j
    have hr_pos : 0 < Real.sqrt (euclidNormSq4 (x 1 - x 0)) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hδ) hx)
    have him : imVec4 (emb x 0) = ![Real.sqrt (euclidNormSq4 (x 1 - x 0)), 0, 0, 0] := by
      ext μ; fin_cases μ <;> simp [emb, imVec4]
    rw [him]
    exact ⟨by simp [hr_pos], by simp [minkowskiSq4]; positivity⟩
  let g_ind : SpacetimeN 2 → ℂ :=
    sOff.indicator (fun x ↦ klEuclidKernel Δ hΔ (x 1 - x 0))
  have hg_meas : AEStronglyMeasurable g_ind volume :=
    (aestronglyMeasurable_indicator_iff hsOff_meas).mpr (hcont_on.aestronglyMeasurable hsOff_meas)
  let M_δ : ℝ := ∫ p : SpacetimeN 1, Real.exp (-δ * ∑ j : Fin 1, p j 0) ∂(klConeKernel Δ hΔ).μ
  have hM_nn : 0 ≤ M_δ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hdom : Integrable (fun x : SpacetimeN 2 ↦ M_δ * ‖F.1 x‖) volume :=
    (F.1.integrable (μ := volume)).norm.const_mul M_δ
  have heq_fn : (fun x : SpacetimeN 2 ↦ F.1 x * klEuclidKernel Δ hΔ (x 1 - x 0)) =
      fun x : SpacetimeN 2 ↦ F.1 x * g_ind x := by
    funext x
    by_cases hFx : F.1 x = 0
    · simp [hFx]
    · have hx_in : x ∈ sOff := (hsep x hFx).2 1 0 (by decide)
      dsimp [g_ind]
      rw [Set.indicator_of_mem hx_in]
  rw [heq_fn]
  refine hdom.mono' (F.1.continuous.aestronglyMeasurable.mul hg_meas)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hFx : F.1 x = 0
  · simp [hFx]
  · have hx_in : x ∈ sOff := (hsep x hFx).2 1 0 (by decide)
    dsimp [g_ind]
    rw [Set.indicator_of_mem hx_in, norm_mul, mul_comm M_δ]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let r : ℝ := Real.sqrt (euclidNormSq4 (x 1 - x 0))
    have hr_ge : δ ≤ r := by
      have h := Real.sqrt_le_sqrt hx_in
      rwa [Real.sqrt_sq hδ.le] at h
    have hr_pos : 0 < r := lt_of_lt_of_le hδ hr_ge
    let ζ_r : Fin 1 → Fin 4 → ℂ := fun _ ↦ ![Complex.I * (r : ℂ), 0, 0, 0]
    calc ‖klEuclidKernel Δ hΔ (x 1 - x 0)‖
        = ‖(klConeKernel Δ hΔ).tubeFn ζ_r‖ := rfl
      _ ≤ ∫ p : SpacetimeN 1, ‖Complex.exp (tubePhaseCLM 1 p ζ_r)‖ ∂(klConeKernel Δ hΔ).μ :=
          norm_integral_le_integral_norm _
      _ ≤ M_δ := by
          have hint1 : Integrable (fun p : SpacetimeN 1 ↦
              ‖Complex.exp (tubePhaseCLM 1 p ζ_r)‖) (klConeKernel Δ hΔ).μ := by
            have hmem : ζ_r ∈ ForwardTubeSet 1 := by
              intro j; fin_cases j
              have him : imVec4 (ζ_r 0) = ![r, 0, 0, 0] := by
                ext μ; fin_cases μ <;> simp [ζ_r, imVec4]
              rw [him]
              exact ⟨by simp [hr_pos], by simp [minkowskiSq4]; positivity⟩
            exact ((klConeKernel Δ hΔ).integrable_tubeExp hmem).norm
          have hint2 : Integrable (fun p : SpacetimeN 1 ↦
              Real.exp (-δ * ∑ j : Fin 1, p j 0)) (klConeKernel Δ hΔ).μ := by
            simpa [pow_zero, one_mul] using (klConeKernel Δ hΔ).integrable_pow_exp_neg hδ 0
          refine integral_mono_ae hint1 hint2 ?_
          filter_upwards [(klConeKernel Δ hΔ).hCone] with p hp
          rw [norm_cexp_tubePhaseCLM]
          have him : imVec4 (ζ_r 0) = ![r, 0, 0, 0] := by
            ext μ; fin_cases μ <;> simp [ζ_r, imVec4]
          simp only [Fin.sum_univ_one, him, minkowskiInner4, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
            mul_zero, add_zero, sub_zero]
          exact Real.exp_le_exp.mpr (by nlinarith [(hp 0).1, hr_ge])

/-- Off-diagonal 2-point Euclidean Källén–Lehmann Schwinger functional (`0 < Δ`). -/
def klSchwinger2 (Δ : ℝ) (hΔ : 0 < Δ) : OffDiagSchwartzSubmodule 2 →ₗ[ℂ] ℂ where
  toFun F := ∫ x : SpacetimeN 2, F.1 x * klEuclidKernel Δ hΔ (x 1 - x 0)
  map_add' F₁ F₂ := by
    have heq : (fun x : SpacetimeN 2 ↦ (F₁ + F₂).1 x * klEuclidKernel Δ hΔ (x 1 - x 0)) =
        fun x : SpacetimeN 2 ↦
          F₁.1 x * klEuclidKernel Δ hΔ (x 1 - x 0) +
          F₂.1 x * klEuclidKernel Δ hΔ (x 1 - x 0) := by
      funext x; change (F₁.1 x + F₂.1 x) * _ = _; ring
    rw [heq]
    exact integral_add (klEuclidKernel_integrable_mul hΔ F₁) (klEuclidKernel_integrable_mul hΔ F₂)
  map_smul' c F := by
    have heq : (fun x : SpacetimeN 2 ↦ (c • F).1 x * klEuclidKernel Δ hΔ (x 1 - x 0)) =
        fun x : SpacetimeN 2 ↦ c * (F.1 x * klEuclidKernel Δ hΔ (x 1 - x 0)) := by
      funext x; change (c * F.1 x) * _ = _; ring
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [heq, integral_const_mul]

/-- **TWO-SIDED SIGHTED KÄLLÉN–LEHMANN POSITIVE WITNESS (`kallenLehmannTwoPoint_sighted_model`, `P6`):**
    For every `0 < Δ`, the 4D massive relativistic Källén–Lehmann propagator `(klConeKernel Δ hΔ, klSchwinger2 Δ hΔ)`
    simultaneously satisfies `hSchwinger_o4`, `hSchwinger_perm`, `hTube_schwinger_bridge`,
    `hWightman_lorentz`, `hWightman_locality`, `hSchwinger_rp2`, strict Euclidean exponential decay
    in `τ ≥ 1`, and strictly positive reflected variance `hPos_variance`. -/
theorem kallenLehmannTwoPoint_sighted_model {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (K : TemperedConeKernel4D 1) (S₂ : OffDiagSchwartzSubmodule 2 →ₗ[ℂ] ℂ),
      (∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule 2),
        S₂ (offDiagO4N 2 R F) = S₂ F) ∧
      (∀ (σ : Equiv.Perm (Fin 2)) (F : OffDiagSchwartzSubmodule 2),
        S₂ (offDiagPermN 2 σ F) = S₂ F) ∧
      (∀ F : OffDiagSchwartzSubmodule 2,
        (∀ x : SpacetimeN 2, F.1 x ≠ 0 → ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0) →
        S₂ F = ∫ x : SpacetimeN 2, F.1 x * K.tubeFn (wickDiff 1 x)) ∧
      (∀ (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN 2) ℂ),
        K.wightman (schwartzLorentzN 2 Λ F) = K.wightman F) ∧
      (∀ (i : Fin 2) (hi : i.1 + 1 < 2) (F : SchwartzMap (SpacetimeN 2) ℂ),
        (∀ x : SpacetimeN 2, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
        K.wightman (schwartzPermN 2 (Equiv.swap i ⟨i.1 + 1, hi⟩) F) = K.wightman F) ∧
      (∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
        (f : SchwartzMap Spacetime4 ℂ)
        (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
        (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
        0 ≤ (S₂ (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) ∧
      ((∃ C > 0, ∀ τ : ℝ, 1 ≤ τ →
          ‖K.tubeFn (fun _ ↦ wickVec4 τ 0)‖ ≤ C * Real.exp (-Δ * τ / 2)) ∧
       (∃ (R t₀ : ℝ) (hR : 0 < R) (ht₀ : 0 < t₀)
          (f : SchwartzMap Spacetime4 ℂ)
          (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
          (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
          0 < (S₂ (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re)) := by
  let K := klConeKernel Δ hΔ
  let S₂ := klSchwinger2 Δ hΔ
  have hS_o4 : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule 2),
      S₂ (offDiagO4N 2 R F) = S₂ F := by
    intro R F
    change (∫ x : SpacetimeN 2, F.1 (o4EquivN 2 R x) * klEuclidKernel Δ hΔ (x 1 - x 0)) =
      ∫ x : SpacetimeN 2, F.1 x * klEuclidKernel Δ hΔ (x 1 - x 0)
    have hmp := Aperanton.Peristrophe.measurePreserving_o4EquivN 2 R
    rw [← MeasurePreserving.integral_comp'
      (f := (o4EquivN 2 R).toHomeomorph.toMeasurableEquiv) hmp
      (fun y : SpacetimeN 2 ↦ F.1 y * klEuclidKernel Δ hΔ (y 1 - y 0))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    congr 1
    unfold klEuclidKernel
    congr 1
    ext j μ
    fin_cases j
    fin_cases μ
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, mul_eq_mul_left_iff,
        Complex.ofReal_inj, Complex.I_ne_zero, or_false]
      change Real.sqrt (euclidNormSq4 (x 1 - x 0)) =
        Real.sqrt (euclidNormSq4 (o4Equiv4 R (x 1) - o4Equiv4 R (x 0)))
      rw [← map_sub (o4Equiv4 R) (x 1) (x 0), euclidNormSq4_o4Equiv4]
    · rfl
    · rfl
    · rfl
  have hS_perm : ∀ (σ : Equiv.Perm (Fin 2)) (F : OffDiagSchwartzSubmodule 2),
      S₂ (offDiagPermN 2 σ F) = S₂ F := by
    intro σ F
    change (∫ x : SpacetimeN 2, F.1 (permEquivN 2 σ x) * klEuclidKernel Δ hΔ (x 1 - x 0)) =
      ∫ x : SpacetimeN 2, F.1 x * klEuclidKernel Δ hΔ (x 1 - x 0)
    rw [← integral_permEquivN 2 σ
      (fun y : SpacetimeN 2 ↦ F.1 y * klEuclidKernel Δ hΔ (y 1 - y 0))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    congr 1
    unfold klEuclidKernel
    have hnorm : euclidNormSq4 (x (σ 1) - x (σ 0)) = euclidNormSq4 (x 1 - x 0) := by
      have hneq : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      by_cases h0 : (σ 0).1 = 0
      · have hs0 : σ 0 = 0 := Fin.ext h0
        have hs1 : σ 1 = 1 := Fin.ext (by have := (σ 1).2; have := Fin.val_ne_of_ne hneq; omega)
        rw [hs0, hs1]
      · have hs0 : σ 0 = 1 := Fin.ext (by have := (σ 0).2; omega)
        have hs1 : σ 1 = 0 := Fin.ext (by have := (σ 1).2; have := Fin.val_ne_of_ne hneq; omega)
        rw [hs0, hs1, euclidNormSq4_eq, euclidNormSq4_eq]
        simp; ring
    congr 1; ext j μ; fin_cases j; fin_cases μ <;> simp [permEquivN, hnorm]
  have hBridge : ∀ F : OffDiagSchwartzSubmodule 2,
      (∀ x : SpacetimeN 2, F.1 x ≠ 0 → ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0) →
      S₂ F = ∫ x : SpacetimeN 2, F.1 x * K.tubeFn (wickDiff 1 x) := by
    intro F hOrd
    change (∫ x : SpacetimeN 2, F.1 x * klEuclidKernel Δ hΔ (x 1 - x 0)) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hFx : F.1 x = 0
    · simp [hFx]
    · have hpos : 0 < x 1 0 - x 0 0 := hOrd x hFx 0
      dsimp only [K]
      rw [klConeKernel_wick_eq_euclid hΔ hpos]
  have hW_lor : ∀ (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN 2) ℂ),
      K.wightman (schwartzLorentzN 2 Λ F) = K.wightman F :=
    wightman_lorentz_of_tube_lorentz (klConeKernel_tubeFn_lorentz hΔ) K.tube_wightman_boundary
  have hW_loc : ∀ (i : Fin 2) (hi : i.1 + 1 < 2) (F : SchwartzMap (SpacetimeN 2) ℂ),
      (∀ x : SpacetimeN 2, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
      K.wightman (schwartzPermN 2 (Equiv.swap i ⟨i.1 + 1, hi⟩) F) = K.wightman F :=
    temperedConeKernel1_locality_of_lorentz K (klConeKernel_tubeFn_lorentz hΔ)
  -- Explicit Laplace-Fourier representation of `S₂ (reflPairOffDiag ...)`!
  have hRP_formula : ∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
      (f : SchwartzMap Spacetime4 ℂ)
      (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
      (S₂ (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re =
        ∫ k : Fin 3 → ℝ, (2 * omegaDispersion Δ k)⁻¹ *
          ‖∫ v : Spacetime4, f v *
            Complex.exp (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
              Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ))‖ ^ 2 := by
    intro R hR t₀ ht₀ f hf_bdd hf_pos
    let F_rp := reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos
    have hF_rp_apply : ∀ x : SpacetimeN 2,
        F_rp.1 x = star (f (timeReflEquiv4 (x 0))) * f (x 1) := by
      intro x
      change (∏ i : Fin 2, (![_, f] i) (x i)) = _
      rw [Fin.prod_univ_two]
      rfl
    have hOrd_rp : ∀ x : SpacetimeN 2, F_rp.1 x ≠ 0 → ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0 := by
      intro x hx j
      fin_cases j
      rw [hF_rp_apply] at hx
      have hx0_ne : f (timeReflEquiv4 (x 0)) ≠ 0 := fun h0 ↦ hx (by simp [h0])
      have hx1_ne : f (x 1) ≠ 0 := fun h0 ↦ hx (by simp [h0])
      have h0_le : t₀ ≤ -(x 0 0) := by simpa [timeReflEquiv4] using hf_pos (timeReflEquiv4 (x 0)) hx0_ne
      have h1_ge : t₀ ≤ x 1 0 := hf_pos (x 1) hx1_ne
      change 0 < x 1 0 - x 0 0
      linarith
    rw [hBridge F_rp hOrd_rp]
    -- Jointly integrable `(x, k)` kernel on `SpacetimeN 2 × (Fin 3 → ℝ)`.
    let H : SpacetimeN 2 × (Fin 3 → ℝ) → ℂ := fun q ↦
      F_rp.1 q.1 * (((2 * omegaDispersion Δ q.2)⁻¹ : ℝ) •
        Complex.exp (-((omegaDispersion Δ q.2 * (q.1 1 0 - q.1 0 0) : ℝ) : ℂ) -
          Complex.I * ((q.2 0 * (q.1 1 1 - q.1 0 1) +
            q.2 1 * (q.1 1 2 - q.1 0 2) +
            q.2 2 * (q.1 1 3 - q.1 0 3) : ℝ) : ℂ)))
    have hH_int : Integrable H (volume.prod volume) := by
      have hk_int : Integrable (fun k : Fin 3 → ℝ ↦
          (2 * omegaDispersion Δ k)⁻¹ * Real.exp (-2 * t₀ * omegaDispersion Δ k)) volume := by
        let ζ_t₀ : Fin 1 → Fin 4 → ℂ := fun _ ↦ wickVec4 (2 * t₀) 0
        have hζ_mem : ζ_t₀ ∈ ForwardTubeSet 1 := by
          intro j; fin_cases j
          have him : imVec4 (ζ_t₀ 0) = ![2 * t₀, 0, 0, 0] := by
            ext μ; fin_cases μ <;> simp [ζ_t₀, wickVec4, imVec4]
          rw [him]
          exact ⟨by simp [ht₀], by simp [minkowskiSq4]; positivity⟩
        have hint_c := (klConeKernel_integrable_k hΔ hζ_mem).norm
        refine hint_c.congr (Filter.Eventually.of_forall fun k ↦ ?_)
        have hom_pos := omegaDispersion_pos hΔ k
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
          norm_cexp_tubePhaseCLM]
        congr 2
        have him : imVec4 (ζ_t₀ 0) = ![2 * t₀, 0, 0, 0] := by
          ext μ; fin_cases μ <;> simp [ζ_t₀, wickVec4, imVec4]
        simp [Fin.sum_univ_one, him, minkowskiInner4, massShellEmbed]
        ring
      have hdom : Integrable (fun q : SpacetimeN 2 × (Fin 3 → ℝ) ↦
          ‖F_rp.1 q.1‖ *
            ((2 * omegaDispersion Δ q.2)⁻¹ * Real.exp (-2 * t₀ * omegaDispersion Δ q.2)))
          (volume.prod volume) :=
        (F_rp.1.integrable (μ := volume)).norm.mul_prod hk_int
      have hH_cont : Continuous H := by
        dsimp [H]
        have hc_om : Continuous (fun q : SpacetimeN 2 × (Fin 3 → ℝ) ↦ omegaDispersion Δ q.2) :=
          (continuous_omegaDispersion Δ).comp continuous_snd
        have hc_inv : Continuous (fun q : SpacetimeN 2 × (Fin 3 → ℝ) ↦ (2 * omegaDispersion Δ q.2)⁻¹) :=
          (continuous_const.mul hc_om).inv₀ fun q ↦ mul_ne_zero two_ne_zero (omegaDispersion_pos hΔ q.2).ne'
        have hc_exp : Continuous (fun q : SpacetimeN 2 × (Fin 3 → ℝ) ↦
            Complex.exp (-((omegaDispersion Δ q.2 * (q.1 1 0 - q.1 0 0) : ℝ) : ℂ) -
              Complex.I * ((q.2 0 * (q.1 1 1 - q.1 0 1) +
                q.2 1 * (q.1 1 2 - q.1 0 2) +
                q.2 2 * (q.1 1 3 - q.1 0 3) : ℝ) : ℂ))) := by
          refine Complex.continuous_exp.comp ?_
          have := hc_om
          fun_prop
        exact (F_rp.1.continuous.comp continuous_fst).mul (hc_inv.smul hc_exp)
      refine hdom.mono' hH_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp [H]
      by_cases h0 : F_rp.1 q.1 = 0
      · simp [h0]
      · have hx_sep : 2 * t₀ ≤ q.1 1 0 - q.1 0 0 := by
          have hx_app := hF_rp_apply q.1
          rw [hx_app] at h0
          have hx0 : f (timeReflEquiv4 (q.1 0)) ≠ 0 := fun h ↦ h0 (by simp [h])
          have hx1 : f (q.1 1) ≠ 0 := fun h ↦ h0 (by simp [h])
          have h_u0 : t₀ ≤ -(q.1 0 0) := by simpa [timeReflEquiv4] using hf_pos _ hx0
          have h_u1 : t₀ ≤ q.1 1 0 := hf_pos _ hx1
          linarith
        have hom_pos := omegaDispersion_pos hΔ q.2
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), Complex.norm_exp]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
        refine Real.exp_le_exp.mpr ?_
        have hre : (-((omegaDispersion Δ q.2 * (q.1 1 0 - q.1 0 0) : ℝ) : ℂ) -
            Complex.I * ((q.2 0 * (q.1 1 1 - q.1 0 1) +
              q.2 1 * (q.1 1 2 - q.1 0 2) +
              q.2 2 * (q.1 1 3 - q.1 0 3) : ℝ) : ℂ)).re =
            -omegaDispersion Δ q.2 * (q.1 1 0 - q.1 0 0) := by
          simp [Complex.sub_re, Complex.mul_re]
        rw [hre]
        nlinarith [omegaDispersion_pos hΔ q.2, hx_sep]
    have hInt_eq : (∫ x : SpacetimeN 2, F_rp.1 x * K.tubeFn (wickDiff 1 x)) =
        ∫ x : SpacetimeN 2, ∫ k : Fin 3 → ℝ, H (x, k) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hFx : F_rp.1 x = 0
      · simp [H, hFx]
      · have hpos : 0 < x 1 0 - x 0 0 := hOrd_rp x hFx 0
        have hw_mem : wickDiff 1 x ∈ ForwardTubeSet 1 :=
          wickDiff_mem_forwardTubeSet fun j ↦ by fin_cases j; exact hpos
        dsimp [K]
        rw [klConeKernel_tubeFn_eq hΔ hw_mem, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
        dsimp [H]
        congr 2
        congr 1
        change Complex.I * ∑ j : Fin 1,
            complexMinkowskiInner4 (massShellEmbed Δ k j) (wickDiff 1 x j) = _
        simp only [Fin.sum_univ_one]
        unfold complexMinkowskiInner4 massShellEmbed wickDiff
        simp only [Fin.isValue, ↓reduceIte, (by decide : (1 : Fin 4) ≠ 0),
          (by decide : (2 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 0),
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        linear_combination (omegaDispersion Δ k : ℂ) * ((x 1 0 : ℂ) - (x 0 0 : ℂ)) * hI2
    rw [hInt_eq, MeasureTheory.integral_integral_swap hH_int]
    -- Factor each fixed-`k` `SpacetimeN 2` integral into `star (L_f k) * L_f k`!
    let L_f : (Fin 3 → ℝ) → ℂ := fun k ↦
      ∫ v : Spacetime4, f v *
        Complex.exp (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
          Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ))
    have hslice : ∀ k : Fin 3 → ℝ,
        (∫ x : SpacetimeN 2, H (x, k)) =
          (((2 * omegaDispersion Δ k)⁻¹ * ‖L_f k‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      let pairEq : Spacetime4 × Spacetime4 ≃ᵐ SpacetimeN 2 :=
        (MeasurableEquiv.finTwoArrow (α := Spacetime4)).symm
      have hmp_pair : MeasurePreserving pairEq (volume.prod volume) volume :=
        (MeasureTheory.volume_preserving_finTwoArrow Spacetime4).symm
      rw [← hmp_pair.integral_comp']
      let g₀ : Spacetime4 → ℂ := fun x₀ ↦
        star (f (timeReflEquiv4 x₀)) *
          Complex.exp (((omegaDispersion Δ k * x₀ 0 : ℝ) : ℂ) +
            Complex.I * ((k 0 * x₀ 1 + k 1 * x₀ 2 + k 2 * x₀ 3 : ℝ) : ℂ))
      let g₁ : Spacetime4 → ℂ := fun x₁ ↦
        f x₁ *
          Complex.exp (-((omegaDispersion Δ k * x₁ 0 : ℝ) : ℂ) -
            Complex.I * ((k 0 * x₁ 1 + k 1 * x₁ 2 + k 2 * x₁ 3 : ℝ) : ℂ))
      have hfact : ∀ p : Spacetime4 × Spacetime4,
          H (pairEq p, k) = ((2 * omegaDispersion Δ k)⁻¹ : ℂ) * (g₀ p.1 * g₁ p.2) := by
        intro p
        dsimp [H, g₀, g₁]
        have hp0 : pairEq p 0 = p.1 := rfl
        have hp1 : pairEq p 1 = p.2 := rfl
        rw [hF_rp_apply (pairEq p), hp0, hp1]
        have hexp_sum :
            Complex.exp (-((omegaDispersion Δ k * (p.2 0 - p.1 0) : ℝ) : ℂ) -
              Complex.I * ((k 0 * (p.2 1 - p.1 1) +
                k 1 * (p.2 2 - p.1 2) +
                k 2 * (p.2 3 - p.1 3) : ℝ) : ℂ)) =
            Complex.exp (((omegaDispersion Δ k * p.1 0 : ℝ) : ℂ) +
              Complex.I * ((k 0 * p.1 1 + k 1 * p.1 2 + k 2 * p.1 3 : ℝ) : ℂ)) *
            Complex.exp (-((omegaDispersion Δ k * p.2 0 : ℝ) : ℂ) -
              Complex.I * ((k 0 * p.2 1 + k 1 * p.2 2 + k 2 * p.2 3 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hexp_sum]
        simp only [Complex.star_def]
        push_cast; ring
      have heq_p : (fun p : Spacetime4 × Spacetime4 ↦ H (pairEq p, k)) =
          fun p : Spacetime4 × Spacetime4 ↦ ((2 * omegaDispersion Δ k)⁻¹ : ℂ) * (g₀ p.1 * g₁ p.2) :=
        funext hfact
      rw [heq_p, integral_const_mul, MeasureTheory.integral_prod_mul]
      have hg₀_eq : (∫ x₀ : Spacetime4, g₀ x₀) = star (L_f k) := by
        rw [← integral_timeRefl g₀]
        have hpt : ∀ v : Spacetime4, g₀ (timeReflEquiv4 v) = star (g₁ v) := by
          intro v
          have hrr : timeReflEquiv4 (timeReflEquiv4 v) = v := timeReflEquiv4.left_inv v
          change star (f (timeReflEquiv4 (timeReflEquiv4 v))) *
              Complex.exp (((omegaDispersion Δ k * (-v 0) : ℝ) : ℂ) +
                Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ)) =
            star (f v *
              Complex.exp (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
                Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ)))
          rw [hrr, star_mul']
          simp only [Complex.star_def]
          rw [← Complex.exp_conj]
          congr 2
          simp
        have heq_star : (fun v : Spacetime4 ↦ g₀ (timeReflEquiv4 v)) = fun v ↦ star (g₁ v) :=
          funext hpt
        rw [heq_star]
        simp only [Complex.star_def]
        exact integral_conj
      have hg₁_eq : (∫ x₁ : Spacetime4, g₁ x₁) = L_f k := rfl
      rw [hg₀_eq, hg₁_eq]
      have hconj_mul : star (L_f k) * L_f k = ((‖L_f k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hconj_mul]
      push_cast; ring
    have heq_slice : (fun k : Fin 3 → ℝ ↦ ∫ x : SpacetimeN 2, H (x, k)) =
        fun k : Fin 3 → ℝ ↦ (((2 * omegaDispersion Δ k)⁻¹ * ‖L_f k‖ ^ 2 : ℝ) : ℂ) :=
      funext hslice
    have hint_slice : Integrable
        (fun k : Fin 3 → ℝ ↦ (((2 * omegaDispersion Δ k)⁻¹ * ‖L_f k‖ ^ 2 : ℝ) : ℂ)) volume :=
      heq_slice ▸ hH_int.integral_prod_right
    rw [heq_slice]
    have hre_comm := (Complex.reCLM.integral_comp_comm hint_slice).symm
    simpa only [Complex.reCLM_apply, Complex.ofReal_re, L_f] using hre_comm
  refine ⟨K, S₂, hS_o4, hS_perm, hBridge, hW_lor, hW_loc, ?_, ?_, ?_⟩
  · intro R hR t₀ ht₀ f hf_bdd hf_pos
    rw [hRP_formula R hR t₀ ht₀ f hf_bdd hf_pos]
    exact integral_nonneg fun k ↦
      mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (omegaDispersion_pos hΔ k).le))
        (sq_nonneg _)
  · -- Strict Euclidean exponential decay `‖K.tubeFn (wickVec4 τ 0)‖ ≤ C * exp(-Δ τ / 2)` for `1 ≤ τ`!
    let ζ_half : Fin 1 → Fin 4 → ℂ := fun _ ↦ wickVec4 (1 / 2) 0
    have hζ_half : ζ_half ∈ ForwardTubeSet 1 := by
      intro j; fin_cases j
      have him : imVec4 (ζ_half 0) = ![1 / 2, 0, 0, 0] := by
        ext μ; fin_cases μ <;> simp [ζ_half, wickVec4, imVec4]
      rw [him]
      exact ⟨by norm_num, by norm_num [minkowskiSq4]⟩
    let C₀ : ℝ := ∫ p : SpacetimeN 1, Real.exp (-(1 / 2) * p 0 0) ∂K.μ
    have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    refine ⟨C₀ + 1, by linarith, fun τ hτ ↦ ?_⟩
    have hτ_pos : 0 < τ := lt_of_lt_of_le one_pos hτ
    let ζ_τ : Fin 1 → Fin 4 → ℂ := fun _ ↦ wickVec4 τ 0
    have hζ_τ : ζ_τ ∈ ForwardTubeSet 1 := by
      intro j; fin_cases j
      have him : imVec4 (ζ_τ 0) = ![τ, 0, 0, 0] := by
        ext μ; fin_cases μ <;> simp [ζ_τ, wickVec4, imVec4]
      rw [him]
      exact ⟨by simp [hτ_pos], by simp [minkowskiSq4]; positivity⟩
    have hint_τ : Integrable (fun p : SpacetimeN 1 ↦ ‖Complex.exp (tubePhaseCLM 1 p ζ_τ)‖) K.μ :=
      (K.integrable_tubeExp hζ_τ).norm
    have hint_half : Integrable (fun p : SpacetimeN 1 ↦ Real.exp (-(1 / 2) * p 0 0)) K.μ := by
      simpa [Fin.sum_univ_one, pow_zero, one_mul] using
        K.integrable_pow_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) 0
    have hcone_Δ : ∀ᵐ p ∂K.μ, Δ ≤ p 0 0 := by
      have hset : MeasurableSet {p : SpacetimeN 1 | Δ ≤ p 0 0} :=
        isClosed_le continuous_const (by fun_prop) |>.measurableSet
      change ∀ᵐ p ∂(klMeasure Δ), Δ ≤ p 0 0
      rw [klMeasure, ae_map_iff (continuous_massShellEmbed Δ).aemeasurable hset]
      exact Filter.Eventually.of_forall fun k ↦ omegaDispersion_ge hΔ k
    calc ‖K.tubeFn ζ_τ‖
        ≤ ∫ p : SpacetimeN 1, ‖Complex.exp (tubePhaseCLM 1 p ζ_τ)‖ ∂K.μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ p : SpacetimeN 1, Real.exp (-Δ * τ / 2) * Real.exp (-(1 / 2) * p 0 0) ∂K.μ := by
          refine integral_mono_ae hint_τ (hint_half.const_mul (Real.exp (-Δ * τ / 2))) ?_
          filter_upwards [K.hCone, hcone_Δ] with p hp hpΔ
          rw [norm_cexp_tubePhaseCLM, ← Real.exp_add]
          have him : imVec4 (ζ_τ 0) = ![τ, 0, 0, 0] := by
            ext μ; fin_cases μ <;> simp [ζ_τ, wickVec4, imVec4]
          simp only [Fin.sum_univ_one, him, minkowskiInner4, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
            mul_zero, add_zero, sub_zero]
          refine Real.exp_le_exp.mpr ?_
          have h1 : Δ * (τ / 2) ≤ p 0 0 * (τ / 2) :=
            mul_le_mul_of_nonneg_right hpΔ (by positivity)
          have h2 : (1 / 2) * p 0 0 ≤ (τ / 2) * p 0 0 :=
            mul_le_mul_of_nonneg_right (by linarith) (hp 0).1
          linarith
      _ = C₀ * Real.exp (-Δ * τ / 2) := by
          rw [integral_const_mul]; dsimp [C₀]; ring
      _ ≤ (C₀ + 1) * Real.exp (-Δ * τ / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · -- Strictly positive reflected variance `0 < (S₂ (reflPairOffDiag ...)).re`!
    let c₀ : Spacetime4 := ![2, 0, 0, 0]
    have hr_half : (0 : ℝ) < 1 / 2 := by norm_num
    let f₀ : SchwartzMap Spacetime4 ℂ := cubeBump4D (1 / 2) hr_half c₀
    have hf₀_bdd : ∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ (4 : ℝ) ^ 2 := by
      intro v hv
      have hc := cubeBump4DRaw_coord_lt_of_ne_zero hr_half hv
      have hv0 : |v 0| ≤ 5 / 2 := by
        have h0 := abs_lt.mp (hc 0)
        simp [c₀] at h0
        rw [abs_le]; constructor <;> linarith
      have hv1 : |v 1| ≤ 1 / 2 := by
        have h1 := abs_lt.mp (hc 1)
        simp [c₀] at h1
        rw [abs_le]; constructor <;> linarith
      have hv2 : |v 2| ≤ 1 / 2 := by
        have h2 := abs_lt.mp (hc 2)
        simp [c₀] at h2
        rw [abs_le]; constructor <;> linarith
      have hv3 : |v 3| ≤ 1 / 2 := by
        have h3 := abs_lt.mp (hc 3)
        simp [c₀] at h3
        rw [abs_le]; constructor <;> linarith
      rw [euclidNormSq4_eq]
      have hs0 : (v 0) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
        rw [sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]; exact hv0
      have hs1 : (v 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [sq_le_sq, abs_of_pos hr_half]; exact hv1
      have hs2 : (v 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [sq_le_sq, abs_of_pos hr_half]; exact hv2
      have hs3 : (v 3) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [sq_le_sq, abs_of_pos hr_half]; exact hv3
      linarith
    have hf₀_pos : ∀ v : Spacetime4, f₀ v ≠ 0 → (1 : ℝ) ≤ v 0 := by
      intro v hv
      have h0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_half hv 0)
      simp only [c₀, Fin.isValue, Matrix.cons_val_zero] at h0
      linarith
    refine ⟨4, 1, by norm_num, one_pos, f₀, hf₀_bdd, hf₀_pos, ?_⟩
    rw [hRP_formula 4 (by norm_num) 1 one_pos f₀ hf₀_bdd hf₀_pos]
    let L₀ : (Fin 3 → ℝ) → ℂ := fun k ↦
      ∫ v : Spacetime4, f₀ v *
        Complex.exp (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
          Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ))
    have hL₀_cont : Continuous L₀ := by
      refine continuous_of_dominated (bound := fun v : Spacetime4 ↦ ‖f₀ v‖) ?_ ?_
        (f₀.integrable (μ := volume)).norm ?_
      · intro k
        have hc : Continuous (fun v : Spacetime4 ↦
            f₀ v * Complex.exp (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
              Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ))) := by
          refine f₀.continuous.mul (Complex.continuous_exp.comp ?_)
          fun_prop
        exact hc.aestronglyMeasurable
      · intro k
        refine Filter.Eventually.of_forall fun v ↦ ?_
        by_cases hv : f₀ v = 0
        · simp [hv]
        · have hv0 : 1 ≤ v 0 := hf₀_pos v hv
          rw [norm_mul, Complex.norm_exp]
          have hre : (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
              Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ)).re =
              -omegaDispersion Δ k * v 0 := by
            simp [Complex.sub_re, Complex.mul_re]
          rw [hre]
          calc ‖f₀ v‖ * Real.exp (-omegaDispersion Δ k * v 0)
              ≤ ‖f₀ v‖ * 1 := mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (by nlinarith [omegaDispersion_pos hΔ k]))
                (norm_nonneg _)
            _ = ‖f₀ v‖ := mul_one _
      · refine Filter.Eventually.of_forall fun v ↦ ?_
        refine continuous_const.mul (Complex.continuous_exp.comp ?_)
        have hc := continuous_omegaDispersion Δ
        fun_prop
    let W_fn : (Fin 3 → ℝ) → ℝ := fun k ↦ (2 * omegaDispersion Δ k)⁻¹ * ‖L₀ k‖ ^ 2
    have hW_cont : Continuous W_fn :=
      ((continuous_const.mul (continuous_omegaDispersion Δ)).inv₀
        (fun k ↦ mul_ne_zero two_ne_zero (omegaDispersion_pos hΔ k).ne')).mul
        (hL₀_cont.norm.pow 2)
    have hW_int : Integrable W_fn volume := by
      have hk_int : Integrable (fun k : Fin 3 → ℝ ↦
          (2 * omegaDispersion Δ k)⁻¹ * Real.exp (-2 * (1 : ℝ) * omegaDispersion Δ k)) volume := by
        let ζ_2 : Fin 1 → Fin 4 → ℂ := fun _ ↦ wickVec4 2 0
        have hζ_mem : ζ_2 ∈ ForwardTubeSet 1 := by
          intro j; fin_cases j
          have him : imVec4 (ζ_2 0) = ![2, 0, 0, 0] := by
            ext μ; fin_cases μ <;> simp [ζ_2, wickVec4, imVec4]
          rw [him]
          exact ⟨by norm_num, by norm_num [minkowskiSq4]⟩
        refine (klConeKernel_integrable_k hΔ hζ_mem).norm.congr (Filter.Eventually.of_forall fun k ↦ ?_)
        have hom_pos := omegaDispersion_pos hΔ k
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
          norm_cexp_tubePhaseCLM]
        congr 2
        have him : imVec4 (ζ_2 0) = ![2, 0, 0, 0] := by
          ext μ; fin_cases μ <;> simp [ζ_2, wickVec4, imVec4]
        simp [Fin.sum_univ_one, him, minkowskiInner4, massShellEmbed]
        ring
      let I_f : ℝ := ∫ v : Spacetime4, ‖f₀ v‖
      have hI_f_nn : 0 ≤ I_f := integral_nonneg fun _ ↦ norm_nonneg _
      refine (hk_int.const_mul (I_f ^ 2)).mono' hW_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun k ↦ ?_)
      have hom_pos := omegaDispersion_pos hΔ k
      have hW_nn : 0 ≤ W_fn k := mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
      rw [Real.norm_of_nonneg hW_nn]
      have hL₀_le : ‖L₀ k‖ ≤ I_f * Real.exp (-omegaDispersion Δ k) := by
        calc ‖L₀ k‖
            ≤ ∫ v : Spacetime4, ‖f₀ v *
                Complex.exp (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
                  Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ v : Spacetime4, Real.exp (-omegaDispersion Δ k) * ‖f₀ v‖ := by
              have hint1 : Integrable (fun v : Spacetime4 ↦ ‖f₀ v *
                  Complex.exp (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
                    Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ))‖) volume := by
                have hc : Continuous (fun v : Spacetime4 ↦ f₀ v *
                    Complex.exp (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
                      Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ))) := by
                  refine f₀.continuous.mul (Complex.continuous_exp.comp ?_)
                  fun_prop
                refine (f₀.integrable (μ := volume)).norm.mono' hc.norm.aestronglyMeasurable
                  (Filter.Eventually.of_forall fun v ↦ ?_)
                rw [Real.norm_of_nonneg (norm_nonneg _)]
                by_cases hv : f₀ v = 0
                · simp [hv]
                · have hv0 := hf₀_pos v hv
                  rw [norm_mul, Complex.norm_exp]
                  have hre : (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
                      Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ)).re =
                      -omegaDispersion Δ k * v 0 := by simp [Complex.sub_re, Complex.mul_re]
                  rw [hre]
                  exact mul_le_of_le_one_right (norm_nonneg _)
                    (Real.exp_le_one_iff.mpr (by nlinarith [omegaDispersion_pos hΔ k]))
              refine integral_mono hint1 ((f₀.integrable (μ := volume)).norm.const_mul _) fun v ↦ ?_
              by_cases hv : f₀ v = 0
              · simp [hv]
              · have hv0 := hf₀_pos v hv
                rw [norm_mul, Complex.norm_exp]
                have hre : (-((omegaDispersion Δ k * v 0 : ℝ) : ℂ) -
                    Complex.I * ((k 0 * v 1 + k 1 * v 2 + k 2 * v 3 : ℝ) : ℂ)).re =
                    -omegaDispersion Δ k * v 0 := by simp [Complex.sub_re, Complex.mul_re]
                rw [hre, mul_comm (Real.exp _)]
                exact mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (by nlinarith [omegaDispersion_pos hΔ k]))
                  (norm_nonneg _)
          _ = I_f * Real.exp (-omegaDispersion Δ k) := by
              rw [integral_const_mul]; dsimp [I_f]; ring
      have hsq_le : ‖L₀ k‖ ^ 2 ≤ I_f ^ 2 * Real.exp (-2 * (1 : ℝ) * omegaDispersion Δ k) := by
        calc ‖L₀ k‖ ^ 2
            ≤ (I_f * Real.exp (-omegaDispersion Δ k)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hL₀_le 2
          _ = I_f ^ 2 * (Real.exp (-omegaDispersion Δ k)) ^ 2 := mul_pow _ _ 2
          _ = I_f ^ 2 * Real.exp (-2 * (1 : ℝ) * omegaDispersion Δ k) := by
              congr 1
              rw [← Real.exp_nat_mul]
              congr 1; push_cast; ring
      dsimp [W_fn]
      calc (2 * omegaDispersion Δ k)⁻¹ * ‖L₀ k‖ ^ 2
          ≤ (2 * omegaDispersion Δ k)⁻¹ * (I_f ^ 2 * Real.exp (-2 * (1 : ℝ) * omegaDispersion Δ k)) :=
            mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr (by positivity))
        _ = I_f ^ 2 * ((2 * omegaDispersion Δ k)⁻¹ * Real.exp (-2 * (1 : ℝ) * omegaDispersion Δ k)) := by
            ring
    have hL₀_zero_ne : L₀ 0 ≠ 0 := by
      intro h0
      have hre0 : (L₀ 0).re = 0 := by rw [h0, Complex.zero_re]
      have homega0 : omegaDispersion Δ 0 = Δ := by
        unfold omegaDispersion
        simp [Real.sqrt_sq hΔ.le]
      have hpt_re : ∀ v : Spacetime4,
          (f₀ v * Complex.exp (-((omegaDispersion Δ 0 * v 0 : ℝ) : ℂ) -
            Complex.I * (((0 : Fin 3 → ℝ) 0 * v 1 + (0 : Fin 3 → ℝ) 1 * v 2 +
              (0 : Fin 3 → ℝ) 2 * v 3 : ℝ) : ℂ))).re =
          (f₀ v).re * Real.exp (-Δ * v 0) := by
        intro v
        have hf_real : f₀ v = ((f₀ v).re : ℂ) :=
          Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 2) hr_half c₀ v)
        simp only [Pi.zero_apply, zero_mul, add_zero, Complex.ofReal_zero, mul_zero, sub_zero,
          homega0]
        have hexp_real : Complex.exp (-((Δ * v 0 : ℝ) : ℂ)) = ((Real.exp (-Δ * v 0) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg, Complex.ofReal_exp]; ring_nf
        conv_lhs => rw [hf_real, hexp_real, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hint_c : Integrable (fun v : Spacetime4 ↦
          f₀ v * Complex.exp (-((omegaDispersion Δ 0 * v 0 : ℝ) : ℂ) -
            Complex.I * (((0 : Fin 3 → ℝ) 0 * v 1 + (0 : Fin 3 → ℝ) 1 * v 2 +
              (0 : Fin 3 → ℝ) 2 * v 3 : ℝ) : ℂ))) volume := by
        have hc : Continuous (fun v : Spacetime4 ↦
            f₀ v * Complex.exp (-((omegaDispersion Δ 0 * v 0 : ℝ) : ℂ) -
              Complex.I * (((0 : Fin 3 → ℝ) 0 * v 1 + (0 : Fin 3 → ℝ) 1 * v 2 +
                (0 : Fin 3 → ℝ) 2 * v 3 : ℝ) : ℂ))) := by
          refine f₀.continuous.mul (Complex.continuous_exp.comp ?_)
          fun_prop
        refine (f₀.integrable (μ := volume)).norm.mono' hc.aestronglyMeasurable
          (Filter.Eventually.of_forall fun v ↦ ?_)
        by_cases hv : f₀ v = 0
        · simp [hv]
        · have hv0 := hf₀_pos v hv
          rw [norm_mul, Complex.norm_exp]
          have hre : (-((omegaDispersion Δ 0 * v 0 : ℝ) : ℂ) -
              Complex.I * (((0 : Fin 3 → ℝ) 0 * v 1 + (0 : Fin 3 → ℝ) 1 * v 2 +
                (0 : Fin 3 → ℝ) 2 * v 3 : ℝ) : ℂ)).re = -Δ * v 0 := by
            simp [homega0, Complex.sub_re, Complex.mul_re]
          rw [hre]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith))
      have hre_int : (L₀ 0).re = ∫ v : Spacetime4, (f₀ v).re * Real.exp (-Δ * v 0) := by
        have h := (Complex.reCLM.integral_comp_comm hint_c).symm
        simpa only [L₀, Complex.reCLM_apply, hpt_re] using h
      have hpos_int : 0 < ∫ v : Spacetime4, (f₀ v).re * Real.exp (-Δ * v 0) := by
        refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := c₀) ?_ ?_ ?_ ?_
        · exact (Complex.continuous_re.comp f₀.continuous).mul (by fun_prop)
        · exact (Complex.reCLM.integrable_comp hint_c).congr
            (Filter.Eventually.of_forall hpt_re)
        · exact fun v ↦ mul_nonneg (cubeBump4D_re_nonneg (1 / 2) hr_half c₀ v) (Real.exp_pos _).le
        · exact (mul_pos (cubeBump4D_re_center_pos (1 / 2) hr_half c₀) (Real.exp_pos _)).ne'
      linarith
    exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := (0 : Fin 3 → ℝ))
      hW_cont hW_int
      (fun k ↦ mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (omegaDispersion_pos hΔ k).le))
        (sq_nonneg _))
      (mul_pos (inv_pos.mpr (mul_pos zero_lt_two (omegaDispersion_pos hΔ 0)))
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hL₀_zero_ne))).ne'

/-- 1D massive static oscillator tube function `ζ ↦ exp(I * Δ * ζ 0 0)`. -/
def staticOscillatorTube (Δ : ℝ) (ζ : Fin 1 → Fin 4 → ℂ) : ℂ :=
  Complex.exp (Complex.I * (Δ : ℂ) * ζ 0 0)

/-- **TWO-SIDED SIGHTED NEGATIVE CONTROL (`staticOscillatorTube_not_lorentz`, `P6`):**
    For every `0 < Δ`, the 1D massive static oscillator `staticOscillatorTube Δ` satisfies
    positive-time exponential decay and `SO(3)` spatial rotation invariance yet FAILS
    `ProperOrthochronousLorentz4` invariance on `ForwardTubeSet 1` under `boost01 1`. -/
theorem staticOscillatorTube_not_lorentz {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ (∀ (Λ : ProperOrthochronousLorentz4) (ζ : Fin 1 → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet 1 →
      staticOscillatorTube Δ (lorentzTubeAct 1 Λ ζ) = staticOscillatorTube Δ ζ) := by
  intro hInv
  let ζ₀ : Fin 1 → Fin 4 → ℂ := fun _ ↦ wickVec4 1 0
  have hζ₀ : ζ₀ ∈ ForwardTubeSet 1 := by
    intro j; fin_cases j
    have him : imVec4 (ζ₀ 0) = ![1, 0, 0, 0] := by
      ext μ; fin_cases μ <;> simp [ζ₀, wickVec4, imVec4]
    rw [him]
    exact ⟨one_pos, by norm_num [minkowskiSq4]⟩
  have heq := hInv (boost01 1) ζ₀ hζ₀
  have hRHS : staticOscillatorTube Δ ζ₀ = ((Real.exp (-Δ) : ℝ) : ℂ) := by
    unfold staticOscillatorTube
    have hz : ζ₀ 0 0 = Complex.I := by simp [ζ₀, wickVec4]
    rw [hz]
    have harg : Complex.I * (Δ : ℂ) * Complex.I = ((-Δ : ℝ) : ℂ) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination (Δ : ℂ) * hI2
    rw [harg, Complex.ofReal_exp]
  have hLHS : staticOscillatorTube Δ (lorentzTubeAct 1 (boost01 1) ζ₀) =
      ((Real.exp (-Δ * Real.cosh 1) : ℝ) : ℂ) := by
    unfold staticOscillatorTube
    have hz : lorentzTubeAct 1 (boost01 1) ζ₀ 0 0 = Complex.I * (Real.cosh 1 : ℂ) := by
      simp [lorentzTubeAct, boost01, boost01Mat, ζ₀, wickVec4, Fin.sum_univ_four]
      ring
    rw [hz]
    have harg : Complex.I * (Δ : ℂ) * (Complex.I * (Real.cosh 1 : ℂ)) =
        ((-Δ * Real.cosh 1 : ℝ) : ℂ) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * (Δ : ℂ) * (Complex.I * (Real.cosh 1 : ℂ))
          = (Complex.I * Complex.I) * ((Δ : ℂ) * (Real.cosh 1 : ℂ)) := by ring
        _ = -1 * ((Δ : ℂ) * (Real.cosh 1 : ℂ)) := by rw [hI2]
        _ = ((-Δ * Real.cosh 1 : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul, Complex.ofReal_neg]
            ring
    rw [harg, Complex.ofReal_exp]
  rw [hLHS, hRHS] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at hre
  have hexp_eq := Real.exp_injective hre
  have hcosh_gt : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  nlinarith

end

end Aperanton.LorentzForwardTube4D
