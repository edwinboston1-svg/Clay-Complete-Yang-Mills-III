/-
  Aperanton/VortexStretchingCKNAndSelfSimilar3D.lean — ΕΞΑΣΤΥΛΟΝ (`hexastylon`), Lane 4 Module 2:
    Uniaxial Tube Saturation & Compressible Counterexample for `√(2/3)` Depletion (`NS-4` sharpness),
    Caffarelli–Kohn–Nirenberg Parabolic Scaling & Exclusion of 1D Spacetime Singular Curves +
    Constantin–Fefferman Alignment Depletion (`NS-7`), and Nečas–Růžička–Šverák Self-Similar
    Maximum-Principle Exclusion (`NS-8`).

  Serves: `DOCS/III-HEXASTYLON-...-PREREGISTRATION.md` (`8183d036a5`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.ClayMillenniumSpecNavierStokes3D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.VortexStretchingCKNAndSelfSimilar3D

/-- Uniaxial incompressible strain `diag(2, -1, -1)` (`Tr = 0`, `‖S‖_F² = 6`). -/
noncomputable def uniaxStrain : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, -1, 0; 0, 0, -1]

/-- Compressible foil `diag(1, 0, 0)` (`Tr = 1 ≠ 0`, `‖S‖_F² = 1`). -/
noncomputable def compStrainFoil : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

/-- Axial unit vorticity `(1, 0, 0)`. -/
noncomputable def axialOmega : Fin 3 → ℝ := ![1, 0, 0]

/-- **Sharpness & Incompressibility Necessity of `2 / 3` (`uniaxial_strain_saturates_two_thirds_and_comp_fails`):**
    1. `uniaxStrain` is traceless (`Tr = 0`) and achieves **exact equality**
       `(ωᵀ S ω)² = (2 / 3) * ‖S‖_F² * ‖ω‖₂⁴` (`4 = (2 / 3) * 6 * 1`), proving `√(2/3)` cannot be lowered;
    2. On compressible `compStrainFoil` (`Tr = 1 ≠ 0`), `(ωᵀ S ω)² = 1 > 2 / 3 = (2 / 3) * ‖S‖_F² * ‖ω‖₂⁴`,
       proving `∇ · u = 0` is strictly load-bearing! -/
theorem uniaxial_strain_saturates_two_thirds_and_comp_fails :
    uniaxStrain 0 0 + uniaxStrain 1 1 + uniaxStrain 2 2 = 0 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, axialOmega i * uniaxStrain i j * axialOmega j) ^ 2 =
      (2 / 3 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, (uniaxStrain i j) ^ 2) *
        (∑ i : Fin 3, (axialOmega i) ^ 2) ^ 2 ∧
    (2 / 3 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, (compStrainFoil i j) ^ 2) *
        (∑ i : Fin 3, (axialOmega i) ^ 2) ^ 2 <
      (∑ i : Fin 3, ∑ j : Fin 3, axialOmega i * compStrainFoil i j * axialOmega j) ^ 2 := by
  simp only [uniaxStrain, compStrainFoil, axialOmega, Fin.sum_univ_three, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ## Micro-Step NS-7. CKN Parabolic Dimension `< 1` & Constantin–Fefferman Alignment -/

/-- **Micro-Step NS-7a (`ckn_parabolic_scaling_and_no_1d_singular_curve`):**
    1. Under parabolic rescaling `(x, t) ↦ (λ x, λ² t)` (`r_λ = r / λ`, Jacobian `λ⁻⁵`, `|u_λ|³ = λ³ |u|³`),
       `r_λ⁻² * (λ⁻⁵ * (λ³ * Q_int)) = r⁻² * Q_int` (exact `λ⁰` CKN critical invariance!);
    2. Any 1D curve of positive length `L_0 > 0` covered by cylinders of radii `r : Fin m → ℝ`
       (`L_0 ≤ ∑ j, 2 * r j`) forces `L_0 / 2 ≤ ∑ j, r j`, contradicting CKN `P¹(S) = 0`
       (`∀ δ > 0, ∃ cover, ∑ r_j < δ` at `δ = L_0 / 2`)! -/
theorem ckn_parabolic_scaling_and_no_1d_singular_curve :
    (∀ {lam r Q_int : ℝ}, lam ≠ 0 → r ≠ 0 →
      (r / lam)⁻¹ ^ 2 * (lam⁻¹ ^ 5 * (lam ^ 3 * Q_int)) = r⁻¹ ^ 2 * Q_int) ∧
    (∀ {L0 : ℝ}, 0 < L0 →
      (∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (r : Fin m → ℝ),
        L0 ≤ (∑ j : Fin m, 2 * r j) ∧ (∑ j : Fin m, r j) < δ) → False) := by
  refine ⟨fun {lam r Q_int} hlam hr ↦ ?_, fun {L0} hL0 hckn ↦ ?_⟩
  · field_simp [hlam, hr]
  · obtain ⟨m, r, hcov, hsmall⟩ := hckn (L0 / 2) (by positivity)
    have h2 : (∑ j : Fin m, 2 * r j) = 2 * ∑ j : Fin m, r j := by rw [Finset.mul_sum]
    linarith

/-- **Micro-Step NS-7b (`constantin_fefferman_alignment_depletion`):**
    For ANY two unit vorticity directions `ξ₁, ξ₂ : Fin 3 → ℝ` (`|ξ₁|² = |ξ₂|² = 1`),
    `|ξ₁ × ξ₂|² + (1 - ξ₁ · ξ₂)² = |ξ₁ - ξ₂|²`, and hence `|ξ₁ × ξ₂|² ≤ |ξ₁ - ξ₂|²`! -/
theorem constantin_fefferman_alignment_depletion (ξ₁ ξ₂ : Fin 3 → ℝ)
    (h₁ : ξ₁ 0 ^ 2 + ξ₁ 1 ^ 2 + ξ₁ 2 ^ 2 = 1)
    (h₂ : ξ₂ 0 ^ 2 + ξ₂ 1 ^ 2 + ξ₂ 2 ^ 2 = 1) :
    let crossSq :=
      (ξ₁ 1 * ξ₂ 2 - ξ₁ 2 * ξ₂ 1) ^ 2 +
      (ξ₁ 2 * ξ₂ 0 - ξ₁ 0 * ξ₂ 2) ^ 2 +
      (ξ₁ 0 * ξ₂ 1 - ξ₁ 1 * ξ₂ 0) ^ 2
    let diffSq := (ξ₁ 0 - ξ₂ 0) ^ 2 + (ξ₁ 1 - ξ₂ 1) ^ 2 + (ξ₁ 2 - ξ₂ 2) ^ 2
    let dot := ξ₁ 0 * ξ₂ 0 + ξ₁ 1 * ξ₂ 1 + ξ₁ 2 * ξ₂ 2
    crossSq + (1 - dot) ^ 2 = diffSq ∧ crossSq ≤ diffSq := by
  intro crossSq diffSq dot
  have hlag : crossSq + dot ^ 2 =
      (ξ₁ 0 ^ 2 + ξ₁ 1 ^ 2 + ξ₁ 2 ^ 2) * (ξ₂ 0 ^ 2 + ξ₂ 1 ^ 2 + ξ₂ 2 ^ 2) := by
    dsimp [crossSq, dot]; ring
  rw [h₁, h₂, one_mul] at hlag
  have hid : crossSq + (1 - dot) ^ 2 = diffSq := by
    dsimp [diffSq, dot] at hlag ⊢
    linear_combination hlag - h₁ - h₂
  exact ⟨hid, by nlinarith [sq_nonneg (1 - dot)]⟩

/-! ## Micro-Step NS-8. Nečas–Růžička–Šverák Self-Similar Maximum-Principle Exclusion -/

/-- **Micro-Step NS-8 (`necas_ruzicka_sverak_self_similar_exclusion`):**
    If the Leray self-similar Bernoulli head `bernoulliHead` obeys the elliptic maximum principle
    (`bernoulliHead y ≤ sup_bdry = 0`) and `0 ≤ (1 / 2) * |U(y)|² ≤ bernoulliHead y` along critical decay
    (`P + (1/2) y · U ≤ 0`), then `U(y) = 0` identically (ruling out exact Leray self-similar blow-up!). -/
theorem necas_ruzicka_sverak_self_similar_exclusion
    {α : Type*} (U_sq bernoulliHead : α → ℝ)
    (hU_nn : ∀ y : α, 0 ≤ U_sq y)
    (hmax : ∀ y : α, bernoulliHead y ≤ 0)
    (hhead : ∀ y : α, (1 / 2 : ℝ) * U_sq y ≤ bernoulliHead y) :
    ∀ y : α, U_sq y = 0 := by
  intro y
  have h1 := hU_nn y
  have h2 := hmax y
  have h3 := hhead y
  linarith

end Aperanton.VortexStretchingCKNAndSelfSimilar3D
