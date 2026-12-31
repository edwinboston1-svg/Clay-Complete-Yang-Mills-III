import Aperanton.KleinSandwichAndSpectralSumDerivative4D

/-! Known answers of `KleinSandwichAndSpectralSumDerivative4D`, as staked in section 28.2 of the
pair-tensor page before the first compile: for `A = B` the right side of KS2 is `0`; for the
`1 × 1` family `T β = (β)` and `F(β, x) = x²` KS3 gives `2 β₀`; for `F(β, x) = β x` it gives
`2 β₀`. -/

set_option autoImplicit false

open Matrix Finset Filter Topology
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.KleinSandwichAndSpectralSumDerivative4D

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Known answer 1: for `A = B` the right side of KS2 is zero. -/
example {B : Matrix I I ℝ} (hB : B.IsHermitian) (M : ℝ) :
    M * (∑ k, hB.eigenvalues k ^ 2 - ∑ l, hB.eigenvalues l ^ 2 -
      ∑ l, 2 * hB.eigenvalues l * (rayleighDiag hB B l - hB.eigenvalues l)) = 0 := by
  simp [rayleighDiag_self]

/-- The Rayleigh diagonal of the identity is one. -/
lemma rayleighDiag_one {B : Matrix I I ℝ} (hB : B.IsHermitian) (l : I) :
    rayleighDiag hB (1 : Matrix I I ℝ) l = 1 := by
  rw [rayleighDiag_eq_entry, Matrix.mul_one, eigU_conj_mul, Matrix.one_apply_eq]

/-- The Rayleigh diagonal is linear in its matrix (the library's copy of this line is in
    `RungFromOneSidedRatesNoBudget4D`, which this probe does not import). -/
lemma rayleighDiag_smul_probe {B : Matrix I I ℝ} (hB : B.IsHermitian) (c : ℝ)
    (X : Matrix I I ℝ) (l : I) : rayleighDiag hB (c • X) l = c * rayleighDiag hB X l := by
  rw [rayleighDiag_eq_entry, rayleighDiag_eq_entry, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]

/-- The `1 × 1` family `T β = (β)`. -/
def T1 (β : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := β • (1 : Matrix (Fin 1) (Fin 1) ℝ)

lemma T1_herm (β : ℝ) : (T1 β).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by
    rw [Subsingleton.elim j i]
    exact star_trivial _

lemma T1_deriv (β₀ : ℝ) (i j : Fin 1) :
    HasDerivAt (fun b ↦ T1 b i j) ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j) β₀ := by
  simpa [T1] using (hasDerivAt_id β₀).mul_const ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j)

lemma T1_eig (β : ℝ) (l : Fin 1) : (T1_herm β).eigenvalues l = β := by
  have h1 := rayleighDiag_self (T1_herm β) l
  have h2 : rayleighDiag (T1_herm β) (T1 β) l = β * rayleighDiag (T1_herm β) 1 l :=
    rayleighDiag_smul_probe (T1_herm β) β 1 l
  rw [← h1, h2, rayleighDiag_one, mul_one]

/-- Known answer 2: for `T β = (β)` and `F(β, x) = x²`, KS3 gives `2 β₀`. -/
example (β₀ : ℝ) :
    HasDerivAt (fun b ↦ ∑ k, (T1_herm b).eigenvalues k ^ 2) (2 * β₀) β₀ := by
  have h := hasDerivAt_spectralSum_param (T1_deriv β₀) T1_herm (fun _ x ↦ x ^ 2)
    (fun _ x ↦ 2 * x) (fun _ ↦ 0) 1
    (Filter.Eventually.of_forall fun b k l ↦ by
      have e : (T1_herm b).eigenvalues k ^ 2 - (T1_herm β₀).eigenvalues l ^ 2 -
          ((T1_herm b).eigenvalues k - (T1_herm β₀).eigenvalues l) *
            (2 * (T1_herm β₀).eigenvalues l) =
          ((T1_herm b).eigenvalues k - (T1_herm β₀).eigenvalues l) ^ 2 := by ring
      rw [e, abs_of_nonneg (sq_nonneg _), one_mul])
    (fun _ ↦ hasDerivAt_const β₀ _)
    (fun _ ↦ continuousAt_const)
  convert h using 1
  simp [T1_eig, rayleighDiag_one]

/-- Known answer 3: for `T β = (β)` and `F(β, x) = β x`, KS3 gives `2 β₀`. -/
example (β₀ : ℝ) :
    HasDerivAt (fun b ↦ ∑ k, b * (T1_herm b).eigenvalues k) (2 * β₀) β₀ := by
  have h := hasDerivAt_spectralSum_param (T1_deriv β₀) T1_herm (fun b x ↦ b * x)
    (fun b _ ↦ b) (fun l ↦ (T1_herm β₀).eigenvalues l) 0
    (Filter.Eventually.of_forall fun b k l ↦ by
      have e : b * (T1_herm b).eigenvalues k - b * (T1_herm β₀).eigenvalues l -
          ((T1_herm b).eigenvalues k - (T1_herm β₀).eigenvalues l) * b = 0 := by ring
      rw [e]
      simp)
    (fun l ↦ by simpa using (hasDerivAt_id β₀).mul_const ((T1_herm β₀).eigenvalues l))
    (fun _ ↦ continuousAt_id)
  convert h using 1
  simp [T1_eig, rayleighDiag_one]
  ring

end
