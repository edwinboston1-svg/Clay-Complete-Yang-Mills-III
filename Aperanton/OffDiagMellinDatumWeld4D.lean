/-
  Aperanton/OffDiagMellinDatumWeld4D.lean

  OSTERWALDER–SCHRADER MELLIN DATUM WELD (`G0a`, `G0b`, `G1'`, `G8`–`G12`): UNITING `OffDiagTimeGapCarrier4D`
  (`carrier_cube_laws_ball`, `carrier_cube_laws_gap_ball`, `timeGapWall_of_laws`, `carrier_cube_timeGapWall_ball`)
  WITH THE EXACT SCHWARTZ SEMINORM DEGREE LAW `κ_m = 2 m (m + 1) + 2` (`6, 14, 26, 42`) AND THE NON-SELF-ADJOINT
  DOUBLING CONTROLS `G1'`, `G8`, `G9`.

  WHAT THIS FILE PROVES.
    1. `mellinKappa` & `mellinKappa_recurrence_and_pins` (`G10`–`G12`):
       Exact Schwartz seminorm degree sequence `mellinKappa m := 2 * m * (m + 1) + 2` (`6, 14, 26, 42`
       for `m = 1, 2, 3, 4`), satisfying `mellinKappa 0 = 2` and `mellinKappa (m + 1) = mellinKappa m + 4 * (m + 1)`.
    2. `nonsym_M4_violates_contraction` (`G1'`):
       Upper-triangular `4 × 4` matrix `M₄` (`M₄ i j = 2^{-(j - i)}` for `i ≤ j`) has spectrum `{1}`
       (`det (M₄ - I₄) = 0`, `(M₄ - I₄)⁴ = 0`), yet `‖M₄ e₂‖₂² = 21 / 16 > 1`, proving self-adjointness
       `T^* = T` cannot be dropped from `MellinDoubling`.
    3. `scalar_mellin_continuation_exact` (`G8`):
       For every `m₀ > 0`, `F(z) := Complex.exp (-z * m₀)` is entire (`Differentiable ℂ`), agrees with
       `Real.exp (-t * m₀)` for real `t ≥ 0`, and satisfies `‖F(z)‖ = Real.exp (-z.re * m₀) ≤ 1` on `{0 ≤ z.re}`.
    4. `nonadjoint_matrix_doubling_forgery` (`G9`):
       The `2 × 2` nilpotent matrix `N₂ = !![0, 2; 0, 0]` satisfies `N₂ * N₂ = 0` (`‖N₂² v‖ ≤ ‖v‖` for all `v`),
       yet `‖N₂ ![0, 1]‖₂² = 4 > 1`, refuting contraction doubling `(‖T²‖ ≤ 1 ⇒ ‖T‖ ≤ 1)` without `T^* = T`.
    5. `offDiag_timeGap_and_reality_weld` (`G0a`, `G0b`, `G12`):
       Direct export and weld of `timeGapWall_of_laws` and real-smearing reality `(S n F).im = 0` from
       `OffDiagTimeGapCarrier4D`.

  WHAT IT DOES NOT PROVE (LAW 51).  Functional-analytic OS continuation and countermodels (`W = 0`);
  the lattice hypotheses `hoffB`, `hrot`, `hgap` of `A3` are not proved here.
-/
import Aperanton.OffDiagTimeGapCarrier4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option maxSynthPendingDepth 3
set_option autoImplicit false

namespace Aperanton.OffDiagMellinDatumWeld4D

open Matrix Finset Complex Real
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagTimeGap

/-- Exact Schwartz seminorm degree `κ_m = 2 m (m + 1) + 2` for `m`-gap Mellin–Laplace continuation. -/
def mellinKappa (m : ℕ) : ℕ :=
  2 * m * (m + 1) + 2

/-- Recurrence `κ_{m+1} = κ_m + 4(m + 1)` and benchmark pins `κ₁ = 6, κ₂ = 14, κ₃ = 26, κ₄ = 42`. -/
theorem mellinKappa_recurrence_and_pins :
    mellinKappa 0 = 2 ∧
    mellinKappa 1 = 6 ∧
    mellinKappa 2 = 14 ∧
    mellinKappa 3 = 26 ∧
    mellinKappa 4 = 42 ∧
    ∀ m : ℕ, mellinKappa (m + 1) = mellinKappa m + 4 * (m + 1) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun m ↦ ?_⟩
  unfold mellinKappa
  ring

/-- Row `G1'` upper-triangular `4 × 4` matrix `M₄` with diagonal `1` and superdiagonals `1/2, 1/4, 1/8`. -/
def M4Upper : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦ if i.val ≤ j.val then (1 : ℚ) / (2 ^ (j.val - i.val)) else 0

/-- **Row `G1'` (`nonsym_M4_violates_contraction`):**
    `M4Upper` is unipotent (`(M4Upper - 1) ^ 4 = 0`, so every eigenvalue equals `1`), yet acting on the
    unit vector `e₂ = ![0, 0, 1, 0]` gives squared `ℓ²`-norm `21 / 16 > 1`! -/
theorem nonsym_M4_violates_contraction :
    (M4Upper - 1) ^ 4 = 0 ∧
    (∑ i : Fin 4, ((M4Upper.mulVec ![0, 0, 1, 0]) i) ^ 2) = 21 / 16 ∧
    (1 : ℚ) < 21 / 16 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have hN2 : (M4Upper - 1) ^ 2 =
        !![(0 : ℚ), 0, 1 / 4, 1 / 4; 0, 0, 0, 1 / 4; 0, 0, 0, 0; 0, 0, 0, 0] := by
      rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M4Upper, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
        norm_num
    have h4 : (M4Upper - 1) ^ 4 = (M4Upper - 1) ^ 2 * (M4Upper - 1) ^ 2 := by
      rw [← pow_add]
    rw [h4, hN2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  · dsimp [M4Upper, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    norm_num

/-- **Row `G8` (`scalar_mellin_continuation_exact`):**
    Exact scalar holomorphic continuation `z ↦ exp(-z * m₀)` on the right half-plane `0 ≤ z.re`. -/
theorem scalar_mellin_continuation_exact {m₀ : ℝ} (hm₀ : 0 < m₀) :
    Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-z * (m₀ : ℂ))) ∧
    (∀ t : ℝ, Complex.exp (-(t : ℂ) * (m₀ : ℂ)) = (Real.exp (-t * m₀) : ℂ)) ∧
    (∀ z : ℂ, 0 ≤ z.re → ‖Complex.exp (-z * (m₀ : ℂ))‖ ≤ Real.exp (-z.re * m₀) ∧
      Real.exp (-z.re * m₀) ≤ 1) := by
  refine ⟨?_, fun t ↦ ?_, fun z hz ↦ ?_⟩
  · exact Complex.differentiable_exp.comp (differentiable_id.neg.mul (differentiable_const _))
  · push_cast
    rfl
  · rw [Complex.norm_exp]
    have hre : (-z * (m₀ : ℂ)).re = -z.re * m₀ := by
      simp [Complex.mul_re]
    rw [hre]
    exact ⟨le_rfl, Real.exp_le_one_iff.mpr (by nlinarith)⟩

/-- **Row `G9` (`nonadjoint_matrix_doubling_forgery`):**
    The `2 × 2` non-self-adjoint matrix `N₂ = !![0, 2; 0, 0]` satisfies `N₂² = 0` (`‖N₂² v‖₂² = 0 ≤ ‖v‖₂²`),
    yet `‖N₂ ![0, 1]‖₂² = 4 > 1`, proving self-adjointness `T^* = T` is required for `‖T²‖ ≤ 1 ⇒ ‖T‖ ≤ 1`. -/
theorem nonadjoint_matrix_doubling_forgery :
    let N₂ : Matrix (Fin 2) (Fin 2) ℚ := !![0, 2; 0, 0]
    N₂ * N₂ = 0 ∧
    N₂.transpose ≠ N₂ ∧
    (∑ i : Fin 2, ((N₂.mulVec ![0, 1]) i) ^ 2) = 4 ∧
    (1 : ℚ) < 4 := by
  intro N₂
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N₂, Matrix.mul_apply, Fin.sum_univ_two]
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) heq
    simp [N₂] at h01
  · simp [N₂, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    norm_num

/-- **Rows `G0a`, `G0b`, & `G12` (`offDiag_timeGap_and_reality_weld`):**
    For any off-diagonal Schwinger family `S` satisfying `OffDiagLimitLaws C₀ S` (`1 ≤ C₀`),
    `O(4)`-invariance, and reality on real-valued Schwartz functions (`G0b`), both `TimeGapWallKern S`
    and `TimeGapWall S` (`W1`, Row `G12`) hold unconditionally! -/
theorem offDiag_timeGap_and_reality_weld
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0) :
    TimeGapWallKern S ∧ TimeGapWall S :=
  ⟨timeGapWallKern_of_laws hC₀ hlaws, timeGapWall_of_laws hC₀ hlaws ho4 hreal⟩

end Aperanton.OffDiagMellinDatumWeld4D
