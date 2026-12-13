/-
  Aperanton.CurvatureFormIsOneNumberUnderTheSignedAxisPermutations4D
  Part (d2) of the rung tool, the number it is a statement about: a bilinear form on the
  antisymmetric 4 x 4 forms that is invariant under the signed axis permutations is one
  number times the Maxwell form; under the axis permutations alone there is a second
  invariant, the sum over the rows of the squared row sums.
-/
import Aperanton.LadderWeightIsCovariantUnderTheAxisPermutations4D

set_option linter.style.header false

/-!
# The curvature form is one number under the signed axis permutations, and carries a
# second invariant under the axis permutations alone (part (d2) of the rung tool)

A running coupling read as a curvature form (the second variation of a rung's log-density on
linear potentials) is a bilinear form on the antisymmetric `4 × 4` forms `F`, the field
strengths of the linear potentials. This module proves:

* under the `384` signed axis permutations (the axis permutations and the axis reflections)
  every invariant bilinear form `B` satisfies `B F F = (B e₀₁ e₀₁ / 2) · Σ_{μ,ν} (F μ ν)²` at
  every antisymmetric `F`: the curvature form is ONE NUMBER
  (`bilin_eq_mul_maxwellForm_of_signedInvariant`);
* under the `24` axis permutations alone there is a SECOND invariant, `Σ_μ (Σ_ν F μ ν)²`: it is
  unchanged by every axis permutation (`anisoForm_permF`), it changes under the reflection of
  one axis (`6` against `2` on `e₀₁ + e₀₂`, `anisoForm_reflF_witness`), and it is not a multiple
  of the Maxwell form on the antisymmetric forms (`not_exists_anisoForm_eq_mul_maxwellForm`).

The ladder's weight is covariant under the axis permutations (roots 1070 to 1073). Its curvature
form is one number as soon as the rung kernel is covariant under one axis reflection as well;
the second invariant is the channel of the off-diagonal second moments `Σ_z k(z) z_α z_γ`,
`α ≠ γ`, which a reflection kills.
-/

set_option autoImplicit false

namespace Aperanton.CurvatureFormIsOneNumberUnderTheSignedAxisPermutations4D

open Finset

/-- An antisymmetric `4 × 4` form. -/
def IsAntisymm (F : Fin 4 → Fin 4 → ℝ) : Prop := ∀ μ ν, F μ ν = -F ν μ

/-- The Maxwell form `Σ_{μ,ν} (F μ ν)²`. -/
def maxwellForm (F : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ μ, ∑ ν, F μ ν ^ 2

/-- The second invariant of the axis permutations, `Σ_μ (Σ_ν F μ ν)²`. -/
def anisoForm (F : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ μ, (∑ ν, F μ ν) ^ 2

/-- The axis permutation `σ` acting on forms. -/
def permF (σ : Equiv.Perm (Fin 4)) (F : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun μ ν => F (σ μ) (σ ν)

/-- The sign of the reflection of the axis `α` at the index `μ`. -/
def rsign (α μ : Fin 4) : ℝ := if μ = α then -1 else 1

/-- The reflection of the axis `α` acting on forms. -/
def reflF (α : Fin 4) (F : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun μ ν => rsign α μ * rsign α ν * F μ ν

/-- The elementary antisymmetric form `e_{μν}`. -/
def ea (μ ν : Fin 4) : Fin 4 → Fin 4 → ℝ :=
  fun a b => (if a = μ ∧ b = ν then 1 else 0) - (if a = ν ∧ b = μ then 1 else 0)

/-- A bilinear form on `4 × 4` forms invariant under the axis permutations and the axis
reflections. -/
structure SignedInvariant (B : LinearMap.BilinForm ℝ (Fin 4 → Fin 4 → ℝ)) : Prop where
  perm : ∀ (σ : Equiv.Perm (Fin 4)) (F G : Fin 4 → Fin 4 → ℝ),
    B (permF σ F) (permF σ G) = B F G
  refl : ∀ (α : Fin 4) (F G : Fin 4 → Fin 4 → ℝ), B (reflF α F) (reflF α G) = B F G

lemma rsign_sq (α μ : Fin 4) : rsign α μ ^ 2 = 1 := by
  unfold rsign; split_ifs <;> norm_num

/-- The Maxwell form is unchanged by every axis permutation. -/
theorem maxwellForm_permF (σ : Equiv.Perm (Fin 4)) (F : Fin 4 → Fin 4 → ℝ) :
    maxwellForm (permF σ F) = maxwellForm F := by
  unfold maxwellForm permF
  calc ∑ μ, ∑ ν, F (σ μ) (σ ν) ^ 2 = ∑ μ, ∑ ν, F (σ μ) ν ^ 2 :=
        Finset.sum_congr rfl fun μ _ => Equiv.sum_comp σ (fun ν => F (σ μ) ν ^ 2)
    _ = ∑ μ, ∑ ν, F μ ν ^ 2 := Equiv.sum_comp σ (fun μ => ∑ ν, F μ ν ^ 2)

/-- The Maxwell form is unchanged by every axis reflection. -/
theorem maxwellForm_reflF (α : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    maxwellForm (reflF α F) = maxwellForm F := by
  unfold maxwellForm reflF
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_pow, mul_pow, rsign_sq, rsign_sq, one_mul, one_mul]

/-- The second invariant is unchanged by every axis permutation. -/
theorem anisoForm_permF (σ : Equiv.Perm (Fin 4)) (F : Fin 4 → Fin 4 → ℝ) :
    anisoForm (permF σ F) = anisoForm F := by
  unfold anisoForm permF
  calc ∑ μ, (∑ ν, F (σ μ) (σ ν)) ^ 2 = ∑ μ, (∑ ν, F (σ μ) ν) ^ 2 :=
        Finset.sum_congr rfl fun μ _ =>
          congrArg (fun x : ℝ => x ^ 2) (Equiv.sum_comp σ (fun ν => F (σ μ) ν))
    _ =∑ μ, (∑ ν, F μ ν) ^ 2 := Equiv.sum_comp σ (fun μ => (∑ ν, F μ ν) ^ 2)

/-- The first witness `e₀₁ + e₀₂`. -/
def witnessF : Fin 4 → Fin 4 → ℝ := ea 0 1 + ea 0 2

/-- The second witness `e₀₁ + e₂₃`. -/
def witnessG : Fin 4 → Fin 4 → ℝ := ea 0 1 + ea 2 3

theorem witnessF_antisymm : IsAntisymm witnessF := by
  intro μ ν
  fin_cases μ <;> fin_cases ν <;> simp [witnessF, ea]

theorem witnessG_antisymm : IsAntisymm witnessG := by
  intro μ ν
  fin_cases μ <;> fin_cases ν <;> simp [witnessG, ea]

/-- The values of the two forms at the two witnesses. -/
theorem witness_values :
    maxwellForm witnessF = 4 ∧ anisoForm witnessF = 6 ∧
      maxwellForm witnessG = 4 ∧ anisoForm witnessG = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [maxwellForm, anisoForm, witnessF, witnessG, ea, Fin.sum_univ_four] <;> norm_num

/-- The second invariant changes under the reflection of the axis `1`: `6` at `e₀₁ + e₀₂`, `2`
after the reflection. -/
theorem anisoForm_reflF_witness :
    anisoForm witnessF = 6 ∧ anisoForm (reflF 1 witnessF) = 2 := by
  refine ⟨witness_values.2.1, ?_⟩
  simp [anisoForm, reflF, rsign, witnessF, ea, Fin.sum_univ_four]
  norm_num

/-- The second invariant is not unchanged by the axis reflections. -/
theorem anisoForm_reflF_ne : anisoForm (reflF 1 witnessF) ≠ anisoForm witnessF := by
  rw [anisoForm_reflF_witness.1, anisoForm_reflF_witness.2]; norm_num

/-- The second invariant is not a multiple of the Maxwell form on the antisymmetric forms: under
the axis permutations alone the invariant quadratic forms are not one number. -/
theorem not_exists_anisoForm_eq_mul_maxwellForm :
    ¬ ∃ c : ℝ, ∀ F, IsAntisymm F → anisoForm F = c * maxwellForm F := by
  rintro ⟨c, hc⟩
  have h1 := hc witnessF witnessF_antisymm
  have h2 := hc witnessG witnessG_antisymm
  obtain ⟨a1, a2, a3, a4⟩ := witness_values
  rw [a1, a2] at h1
  rw [a3, a4] at h2
  linarith

lemma reflF_ea (α μ ν : Fin 4) : reflF α (ea μ ν) = (rsign α μ * rsign α ν) • ea μ ν := by
  funext a b
  simp only [reflF, ea, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : a = μ ∧ b = ν
  · rw [h1.1, h1.2]
  · by_cases h2 : a = ν ∧ b = μ
    · rw [h2.1, h2.2]; ring
    · rw [ite_eq_right h1, ite_eq_right h2]; ring

lemma permF_ea (σ : Equiv.Perm (Fin 4)) (μ ν : Fin 4) : permF σ (ea (σ μ) (σ ν)) = ea μ ν := by
  funext a b
  simp only [permF, ea, Equiv.apply_eq_iff_eq]

/-- A reflection of an axis in exactly one of two pairs kills the entry of an invariant form at
the two elementary forms. -/
lemma bilin_ea_eq_zero_of_refl (B : LinearMap.BilinForm ℝ (Fin 4 → Fin 4 → ℝ))
    (hB : SignedInvariant B) (α μ ν ρ τ : Fin 4) (h1 : rsign α μ * rsign α ν = -1)
    (h2 : rsign α ρ * rsign α τ = 1) :
    B (ea μ ν) (ea ρ τ) = 0 := by
  have h := hB.refl α (ea μ ν) (ea ρ τ)
  rw [reflF_ea, reflF_ea, h1, h2] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  linarith

/-- The axis permutations carry the diagonal entries of an invariant form onto one another. -/
lemma bilin_ea_diag (B : LinearMap.BilinForm ℝ (Fin 4 → Fin 4 → ℝ)) (hB : SignedInvariant B)
    (σ : Equiv.Perm (Fin 4)) (μ ν μ' ν' : Fin 4) (hμ : σ μ = μ') (hν : σ ν = ν') :
    B (ea μ' ν') (ea μ' ν') = B (ea μ ν) (ea μ ν) := by
  subst hμ hν
  have h := hB.perm σ (ea (σ μ) (σ ν)) (ea (σ μ) (σ ν))
  rw [permF_ea] at h
  exact h.symm

/-- An antisymmetric form is the combination of the six elementary forms with its six entries. -/
lemma decomp (F : Fin 4 → Fin 4 → ℝ) (hF : IsAntisymm F) :
    F = F 0 1 • ea 0 1 + F 0 2 • ea 0 2 + F 0 3 • ea 0 3 + F 1 2 • ea 1 2 + F 1 3 • ea 1 3 +
      F 2 3 • ea 2 3 := by
  have hd : ∀ μ, F μ μ = 0 := fun μ => by have := hF μ μ; linarith
  funext a b
  fin_cases a <;> fin_cases b <;> simp [ea, hd] <;>
    linarith [hF 1 0, hF 2 0, hF 3 0, hF 2 1, hF 3 1, hF 3 2]

/-- The Maxwell form of an antisymmetric form is twice the sum of the squares of its six entries. -/
lemma maxwellForm_of_antisymm (F : Fin 4 → Fin 4 → ℝ) (hF : IsAntisymm F) :
    maxwellForm F =
      2 * (F 0 1 ^ 2 + F 0 2 ^ 2 + F 0 3 ^ 2 + F 1 2 ^ 2 + F 1 3 ^ 2 + F 2 3 ^ 2) := by
  have hd : ∀ μ, F μ μ = 0 := fun μ => by have := hF μ μ; linarith
  simp only [maxwellForm, Fin.sum_univ_four, hd]
  rw [hF 1 0, hF 2 0, hF 3 0, hF 2 1, hF 3 1, hF 3 2]
  ring

/-- **The curvature form is one number under the signed axis permutations.** A bilinear form on
`4 × 4` forms that is invariant under the axis permutations and the axis reflections is, on every
antisymmetric form, the multiple `B e₀₁ e₀₁ / 2` of the Maxwell form. -/
theorem bilin_eq_mul_maxwellForm_of_signedInvariant
    (B : LinearMap.BilinForm ℝ (Fin 4 → Fin 4 → ℝ)) (hB : SignedInvariant B)
    (F : Fin 4 → Fin 4 → ℝ) (hF : IsAntisymm F) :
    B F F = (B (ea 0 1) (ea 0 1) / 2) * maxwellForm F := by
  have off := bilin_ea_eq_zero_of_refl B hB
  have dg := bilin_ea_diag B hB
  have hexp : B F F =
      B (F 0 1 • ea 0 1 + F 0 2 • ea 0 2 + F 0 3 • ea 0 3 + F 1 2 • ea 1 2 + F 1 3 • ea 1 3 +
        F 2 3 • ea 2 3)
        (F 0 1 • ea 0 1 + F 0 2 • ea 0 2 + F 0 3 • ea 0 3 + F 1 2 • ea 1 2 + F 1 3 • ea 1 3 +
        F 2 3 • ea 2 3) := by
    conv_lhs => rw [decomp F hF]
  rw [hexp, maxwellForm_of_antisymm F hF]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [off 1 0 1 0 2 (by norm_num [rsign]) (by norm_num [rsign]),
    off 1 0 1 0 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 0 0 1 1 2 (by norm_num [rsign]) (by norm_num [rsign]),
    off 0 0 1 1 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 0 0 1 2 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 2 0 2 0 1 (by norm_num [rsign]) (by norm_num [rsign]),
    off 2 0 2 0 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 0 0 2 1 2 (by norm_num [rsign]) (by norm_num [rsign]),
    off 0 0 2 1 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 0 0 2 2 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 3 0 3 0 1 (by norm_num [rsign]) (by norm_num [rsign]),
    off 3 0 3 0 2 (by norm_num [rsign]) (by norm_num [rsign]),
    off 0 0 3 1 2 (by norm_num [rsign]) (by norm_num [rsign]),
    off 0 0 3 1 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 0 0 3 2 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 2 1 2 0 1 (by norm_num [rsign]) (by norm_num [rsign]),
    off 1 1 2 0 2 (by norm_num [rsign]) (by norm_num [rsign]),
    off 1 1 2 0 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 2 1 2 1 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 1 1 2 2 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 3 1 3 0 1 (by norm_num [rsign]) (by norm_num [rsign]),
    off 1 1 3 0 2 (by norm_num [rsign]) (by norm_num [rsign]),
    off 1 1 3 0 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 3 1 3 1 2 (by norm_num [rsign]) (by norm_num [rsign]),
    off 1 1 3 2 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 2 2 3 0 1 (by norm_num [rsign]) (by norm_num [rsign]),
    off 3 2 3 0 2 (by norm_num [rsign]) (by norm_num [rsign]),
    off 2 2 3 0 3 (by norm_num [rsign]) (by norm_num [rsign]),
    off 3 2 3 1 2 (by norm_num [rsign]) (by norm_num [rsign]),
    off 2 2 3 1 3 (by norm_num [rsign]) (by norm_num [rsign])]
  simp only [dg (Equiv.swap 1 2) 0 1 0 2 (by decide) (by decide),
    dg (Equiv.swap 1 3) 0 1 0 3 (by decide) (by decide),
    dg (Equiv.swap 0 2 * Equiv.swap 0 1) 0 1 1 2 (by decide) (by decide),
    dg (Equiv.swap 0 3 * Equiv.swap 0 1) 0 1 1 3 (by decide) (by decide),
    dg (Equiv.swap 0 2 * Equiv.swap 1 3) 0 1 2 3 (by decide) (by decide)]
  ring

/-- The Maxwell form is a signed invariant: the one number is attained. -/
theorem maxwellForm_signedInvariant (σ : Equiv.Perm (Fin 4)) (α : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    maxwellForm (permF σ F) = maxwellForm F ∧ maxwellForm (reflF α F) = maxwellForm F :=
  ⟨maxwellForm_permF σ F, maxwellForm_reflF α F⟩

end Aperanton.CurvatureFormIsOneNumberUnderTheSignedAxisPermutations4D
