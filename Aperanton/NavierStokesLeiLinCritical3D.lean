/-
  Aperanton/NavierStokesLeiLinCritical3D.lean -- THE LEAN BLOCK OF THE OPERATOR'S PASTE OF
  2026-11-17 FOR LANE 4: THE INEQUALITY BEHIND LEI AND LIN'S THEOREM ON FINITE SUMS,
  `(Σ a)² − ν X₁ ≤ −(ν − X₋₁) X₁ ≤ 0` WHEN `X₋₁ ≤ ν`, AND A WITNESS WITH `X₋₁ < ν` AND ENERGY AND
  ENSTROPHY ABOVE ANY BOUND.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 40 (staked before this module, commit 18a9b28353).  The statements are the paste's; the
  module is landed by seat iii-6f, 2026-11-17.  The inequality is the Cauchy-Schwarz step of
  Z. Lei and F. Lin, Comm. Pure Appl. Math. 64 (2011); W = 0.

  WHAT THIS IS NOT.  A statement on a solution of the Navier-Stokes equations: no field, no
  time and no differential equation is in this module.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

@[expose] public section

namespace Aperanton.NavierStokesLeiLinCritical3D

/-- On a finite set of wavenumbers `k i > 0` with amplitudes `a i ≥ 0`: if `X₋₁ = Σ a/k ≤ ν`, the
square of `Σ a` minus `ν X₁`, `X₁ = Σ k a`, is at most `−(ν − X₋₁) X₁`, which is not positive. -/
theorem lei_lin_critical_wiener_dissipation
    {ι : Type*} (s : Finset ι) (ν : ℝ) (k a : ι → ℝ)
    (hk : ∀ i ∈ s, 0 < k i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hcrit : (∑ i ∈ s, a i / k i) ≤ ν) :
    let X_inv := ∑ i ∈ s, a i / k i
    let X_one := ∑ i ∈ s, k i * a i
    (∑ i ∈ s, a i) ^ 2 - ν * X_one ≤ -(ν - X_inv) * X_one ∧
    -(ν - X_inv) * X_one ≤ 0 := by
  intro X_inv X_one
  have h_eq : ∀ i ∈ s, a i = Real.sqrt (a i / k i) * Real.sqrt (k i * a i) := by
    intro i hi
    have hki : 0 < k i := hk i hi
    have hai : 0 ≤ a i := ha i hi
    rw [← Real.sqrt_mul (div_nonneg hai (le_of_lt hki))]
    have hmul : (a i / k i) * (k i * a i) = a i ^ 2 := by field_simp [ne_of_gt hki]
    rw [hmul, Real.sqrt_sq hai]
  have h_sum_eq : (∑ i ∈ s, a i) =
      ∑ i ∈ s, Real.sqrt (a i / k i) * Real.sqrt (k i * a i) :=
    Finset.sum_congr rfl h_eq
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (a i / k i)) (fun i => Real.sqrt (k i * a i))
  have h_sq1 : (∑ i ∈ s, Real.sqrt (a i / k i) ^ 2) = X_inv := by
    apply Finset.sum_congr rfl; intro i hi
    exact Real.sq_sqrt (div_nonneg (ha i hi) (le_of_lt (hk i hi)))
  have h_sq2 : (∑ i ∈ s, Real.sqrt (k i * a i) ^ 2) = X_one := by
    apply Finset.sum_congr rfl; intro i hi
    exact Real.sq_sqrt (mul_nonneg (le_of_lt (hk i hi)) (ha i hi))
  rw [← h_sum_eq, h_sq1, h_sq2] at h_cs
  have hX1_nonneg : 0 ≤ X_one :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (le_of_lt (hk i hi)) (ha i hi))
  constructor
  · linarith
  · nlinarith

/-- For every viscosity `ν > 0` and every bound `M > 0` there are `K, A > 0` with `A / K < ν`,
`M < A²` and `M < K² A²`. -/
theorem supercritical_energy_enstrophy_subcritical_Xinv_witness
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 < M) :
    ∃ K A : ℝ, 0 < K ∧ 0 < A ∧ A / K < ν ∧ M < A ^ 2 ∧ M < K ^ 2 * A ^ 2 := by
  let K : ℝ := (2 / ν) * (M + 1) + 1
  let A : ℝ := (ν / 2) * K
  have hK_gt1 : 1 < K := by
    have hpos : 0 < (2 / ν) * (M + 1) := by positivity
    dsimp [K]
    linarith
  have hK_pos : 0 < K := by linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_gt : M + 1 < A := by
    dsimp [A, K]
    have h1 : (ν / 2) * ((2 / ν) * (M + 1) + 1) = M + 1 + ν / 2 := by
      field_simp [ne_of_gt hν]
    linarith
  refine ⟨K, A, hK_pos, hA_pos, ?_, ?_, ?_⟩
  · dsimp [A]; rw [mul_div_cancel_right₀ _ (ne_of_gt hK_pos)]; linarith
  · have : (M + 1) ^ 2 < A ^ 2 := sq_lt_sq' (by linarith) hA_gt
    nlinarith
  · have hA2 : M < A ^ 2 := by
      have : (M + 1) ^ 2 < A ^ 2 := sq_lt_sq' (by linarith) hA_gt
      nlinarith
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    nlinarith

end Aperanton.NavierStokesLeiLinCritical3D

#print axioms Aperanton.NavierStokesLeiLinCritical3D.lei_lin_critical_wiener_dissipation
#print axioms Aperanton.NavierStokesLeiLinCritical3D.supercritical_energy_enstrophy_subcritical_Xinv_witness
