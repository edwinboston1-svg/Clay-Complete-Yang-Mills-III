/-
  Aperanton/TwoHalvesOfATwoFormAndAxisReflection4D.lean -- THE TWO HALVES OF A TWO-FORM IN FOUR
  DIMENSIONS: THE REFLECTION OF AN AXIS EXCHANGES THEM, AND A DENSITY THAT WEIGHTS THEM BY `a` AND
  `b` IS UNCHANGED BY THE REFLECTION EXACTLY WHEN `a = b`.

  `F : Fin 4 → Fin 4 → ℝ` is a two-form through its six components `F 0 1`, `F 0 2`, `F 0 3`,
  `F 1 2`, `F 3 1`, `F 2 3`; `evalPontryaginDual4D F = F 0 1 * F 2 3 + F 0 2 * F 3 1 + F 0 3 * F 1 2`
  and the reflection `axisReflect4D lam` of the axis `lam` are those of
  `PureUVCellAveragedSymanzikIsotropyAndUrsell4D`.

  `sixSq F`: the sum of the squares of the six components.
  `selfDualSq F = ((F 0 1 + F 2 3)² + (F 0 2 + F 3 1)² + (F 0 3 + F 1 2)²) / 2`,
  `antiSelfDualSq F`: the same with the differences.
  `selfDualSq_nonneg`, `antiSelfDualSq_nonneg`.
  `selfDualSq_add_antiSelfDualSq`: the two add to `sixSq F`.
  `selfDualSq_sub_antiSelfDualSq`: their difference is `2 * evalPontryaginDual4D F`.
  `two_pontryagin_abs_le`: `|2 * evalPontryaginDual4D F| ≤ sixSq F`.
  `pontryagin_axisReflect`: the reflection of an axis changes the sign of `evalPontryaginDual4D`.
  `sixSq_axisReflect`: it does not change `sixSq`.
  `selfDualSq_axisReflect`, `antiSelfDualSq_axisReflect`: it exchanges the two halves.
  `twoHalvesDensity a b F = a * selfDualSq F + b * antiSelfDualSq F`.
  `twoHalvesDensity_axisReflect`: the density with weights `a`, `b` of the reflected form is the
  density with weights `b`, `a` of the form.
  `twoHalvesDensity_reflection_invariant_iff`: the density is unchanged by the reflection of an
  axis, for every form, exactly when `a = b`.
  `interpolatingDensity ε g F = (1/ε²) antiSelfDualSq F + (1/(2g²)) (selfDualSq F - antiSelfDualSq F)`.
  `interpolatingDensity_eq`: it is the density with the weights `1/(2g²)` and `1/ε² - 1/(2g²)`.
  `interpolatingDensity_eq_sixSq`: it is `(1/(2ε²)) sixSq F + (1/(2g²) - 1/(2ε²)) (2 evalPontryaginDual4D F)`.
  `interpolatingDensity_ge`: for `g > 0` it is at least `(1/ε² - 1/(2g²)) antiSelfDualSq F`.
  `interpolatingDensity_reflection_invariant_iff`: for `ε > 0`, `g > 0` it is unchanged by the
  reflection of an axis, for every form, exactly when `ε = g`.

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Mathlib
import Aperanton.PureUVCellAveragedSymanzikIsotropyAndUrsell4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.TwoHalvesOfATwoForm4D

open Aperanton.PureUVCellAveragedSymanzikIsotropyAndUrsell4D

/-- The sum of the squares of the six components of a two-form. -/
def sixSq (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  F 0 1 ^ 2 + F 0 2 ^ 2 + F 0 3 ^ 2 + F 1 2 ^ 2 + F 3 1 ^ 2 + F 2 3 ^ 2

/-- The square of the first half of a two-form. -/
noncomputable def selfDualSq (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ((F 0 1 + F 2 3) ^ 2 + (F 0 2 + F 3 1) ^ 2 + (F 0 3 + F 1 2) ^ 2) / 2

/-- The square of the second half of a two-form. -/
noncomputable def antiSelfDualSq (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ((F 0 1 - F 2 3) ^ 2 + (F 0 2 - F 3 1) ^ 2 + (F 0 3 - F 1 2) ^ 2) / 2

theorem selfDualSq_nonneg (F : Fin 4 → Fin 4 → ℝ) : 0 ≤ selfDualSq F := by
  unfold selfDualSq
  positivity

theorem antiSelfDualSq_nonneg (F : Fin 4 → Fin 4 → ℝ) : 0 ≤ antiSelfDualSq F := by
  unfold antiSelfDualSq
  positivity

theorem selfDualSq_add_antiSelfDualSq (F : Fin 4 → Fin 4 → ℝ) :
    selfDualSq F + antiSelfDualSq F = sixSq F := by
  unfold selfDualSq antiSelfDualSq sixSq
  ring

theorem selfDualSq_sub_antiSelfDualSq (F : Fin 4 → Fin 4 → ℝ) :
    selfDualSq F - antiSelfDualSq F = 2 * evalPontryaginDual4D F := by
  unfold selfDualSq antiSelfDualSq evalPontryaginDual4D
  ring

/-- Twice the form `F₀₁F₂₃ + F₀₂F₃₁ + F₀₃F₁₂` is at most the sum of the six squares. -/
theorem two_pontryagin_abs_le (F : Fin 4 → Fin 4 → ℝ) :
    |2 * evalPontryaginDual4D F| ≤ sixSq F := by
  have h1 := selfDualSq_nonneg F
  have h2 := antiSelfDualSq_nonneg F
  have h3 := selfDualSq_add_antiSelfDualSq F
  have h4 := selfDualSq_sub_antiSelfDualSq F
  rw [abs_le]
  constructor <;> linarith

/-- The reflection of an axis changes the sign of `F₀₁F₂₃ + F₀₂F₃₁ + F₀₃F₁₂`. -/
theorem pontryagin_axisReflect (lam : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    evalPontryaginDual4D (axisReflect4D lam F) = -evalPontryaginDual4D F := by
  fin_cases lam <;> simp [evalPontryaginDual4D, axisReflect4D] <;> ring

/-- The reflection of an axis does not change the sum of the six squares. -/
theorem sixSq_axisReflect (lam : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    sixSq (axisReflect4D lam F) = sixSq F := by
  fin_cases lam <;> simp [sixSq, axisReflect4D]

/-- **THE REFLECTION OF AN AXIS EXCHANGES THE TWO HALVES.** -/
theorem selfDualSq_axisReflect (lam : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    selfDualSq (axisReflect4D lam F) = antiSelfDualSq F := by
  have h1 := selfDualSq_add_antiSelfDualSq (axisReflect4D lam F)
  have h2 := selfDualSq_sub_antiSelfDualSq (axisReflect4D lam F)
  have h3 := selfDualSq_add_antiSelfDualSq F
  have h4 := selfDualSq_sub_antiSelfDualSq F
  rw [sixSq_axisReflect] at h1
  rw [pontryagin_axisReflect] at h2
  linarith

theorem antiSelfDualSq_axisReflect (lam : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    antiSelfDualSq (axisReflect4D lam F) = selfDualSq F := by
  have h1 := selfDualSq_add_antiSelfDualSq (axisReflect4D lam F)
  have h2 := selfDualSq_sub_antiSelfDualSq (axisReflect4D lam F)
  have h3 := selfDualSq_add_antiSelfDualSq F
  have h4 := selfDualSq_sub_antiSelfDualSq F
  rw [sixSq_axisReflect] at h1
  rw [pontryagin_axisReflect] at h2
  linarith

/-- The density that weights the two halves of a two-form by `a` and `b`. -/
noncomputable def twoHalvesDensity (a b : ℝ) (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  a * selfDualSq F + b * antiSelfDualSq F

theorem twoHalvesDensity_axisReflect (a b : ℝ) (lam : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    twoHalvesDensity a b (axisReflect4D lam F) = twoHalvesDensity b a F := by
  unfold twoHalvesDensity
  rw [selfDualSq_axisReflect, antiSelfDualSq_axisReflect]
  ring

theorem selfDualTestForm_halves :
    selfDualSq selfDualTestForm4D = 6 ∧ antiSelfDualSq selfDualTestForm4D = 0 := by
  constructor
  · norm_num [selfDualSq, selfDualTestForm4D, Fin.lt_def]
  · norm_num [antiSelfDualSq, selfDualTestForm4D, Fin.lt_def]

/-- **A DENSITY OF THE TWO HALVES IS UNCHANGED BY THE REFLECTION OF AN AXIS EXACTLY WHEN THE TWO
WEIGHTS ARE EQUAL.** -/
theorem twoHalvesDensity_reflection_invariant_iff (a b : ℝ) (lam : Fin 4) :
    (∀ F, twoHalvesDensity a b (axisReflect4D lam F) = twoHalvesDensity a b F) ↔ a = b := by
  constructor
  · intro h
    have h1 := h selfDualTestForm4D
    rw [twoHalvesDensity_axisReflect] at h1
    unfold twoHalvesDensity at h1
    rw [selfDualTestForm_halves.1, selfDualTestForm_halves.2] at h1
    linarith
  · rintro rfl F
    rw [twoHalvesDensity_axisReflect]

/-- The density with one parameter `ε` beside the coupling `g`: `1/ε²` times the second half plus
`1/(2g²)` times the difference of the two halves. -/
noncomputable def interpolatingDensity (ε g : ℝ) (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 / ε ^ 2) * antiSelfDualSq F + (1 / (2 * g ^ 2)) * (selfDualSq F - antiSelfDualSq F)

theorem interpolatingDensity_eq (ε g : ℝ) (F : Fin 4 → Fin 4 → ℝ) :
    interpolatingDensity ε g F =
      twoHalvesDensity (1 / (2 * g ^ 2)) (1 / ε ^ 2 - 1 / (2 * g ^ 2)) F := by
  unfold interpolatingDensity twoHalvesDensity
  ring

theorem interpolatingDensity_eq_sixSq (ε g : ℝ) (F : Fin 4 → Fin 4 → ℝ) :
    interpolatingDensity ε g F =
      (1 / (2 * ε ^ 2)) * sixSq F +
        (1 / (2 * g ^ 2) - 1 / (2 * ε ^ 2)) * (2 * evalPontryaginDual4D F) := by
  rw [← selfDualSq_add_antiSelfDualSq, ← selfDualSq_sub_antiSelfDualSq]
  unfold interpolatingDensity
  ring

theorem interpolatingDensity_ge (ε : ℝ) {g : ℝ} (hg : 0 < g) (F : Fin 4 → Fin 4 → ℝ) :
    (1 / ε ^ 2 - 1 / (2 * g ^ 2)) * antiSelfDualSq F ≤ interpolatingDensity ε g F := by
  rw [interpolatingDensity_eq]
  unfold twoHalvesDensity
  have h : 0 ≤ 1 / (2 * g ^ 2) * selfDualSq F :=
    mul_nonneg (by positivity) (selfDualSq_nonneg F)
  linarith

/-- **THE ONE-PARAMETER DENSITY IS UNCHANGED BY THE REFLECTION OF AN AXIS EXACTLY AT `ε = g`.** -/
theorem interpolatingDensity_reflection_invariant_iff {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g)
    (lam : Fin 4) :
    (∀ F, interpolatingDensity ε g (axisReflect4D lam F) = interpolatingDensity ε g F) ↔
      ε = g := by
  have key : (∀ F, interpolatingDensity ε g (axisReflect4D lam F) = interpolatingDensity ε g F) ↔
      1 / (2 * g ^ 2) = 1 / ε ^ 2 - 1 / (2 * g ^ 2) := by
    simp only [interpolatingDensity_eq]
    exact twoHalvesDensity_reflection_invariant_iff _ _ lam
  rw [key]
  constructor
  · intro h
    have e : 1 / (2 * g ^ 2) = (1 / 2) * (1 / g ^ 2) := by ring
    rw [e] at h
    have h2 : 1 / g ^ 2 = 1 / ε ^ 2 := by linarith
    have h3 : g ^ 2 = ε ^ 2 := by
      have := congrArg (fun x : ℝ ↦ x⁻¹) h2
      simpa [one_div] using this
    have h4 : (g - ε) * (g + ε) = 0 := by
      have h5 : (g - ε) * (g + ε) = g ^ 2 - ε ^ 2 := by ring
      rw [h5, h3, sub_self]
    rcases mul_eq_zero.mp h4 with h6 | h6
    · linarith
    · linarith
  · rintro rfl
    ring

end Aperanton.TwoHalvesOfATwoForm4D
