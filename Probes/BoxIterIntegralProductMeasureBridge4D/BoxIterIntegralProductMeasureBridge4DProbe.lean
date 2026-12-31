import Aperanton.BoxIterIntegralProductMeasureBridge4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D

/-- The known answer in dimension `0`: the box is one point of volume one, and both sides are
    the value of `f` at that point. -/
example {a b : ℝ} (hab : a ≤ b) {f : (Fin 0 → ℝ) → ℝ} (hf : Continuous f) :
    ∫ x in boxSet 0 a b, f x = f Fin.elim0 :=
  (boxIterIntegral_eq_setIntegral hab 0 hf).symm

/-- The known answer in dimension `1`: the Lebesgue integral of `1` over the box `[a, b]` is
    the length `b - a`. -/
example {a b : ℝ} (hab : a ≤ b) : ∫ _x in boxSet 1 a b, (1 : ℝ) = b - a := by
  rw [← boxIterIntegral_eq_setIntegral hab 1 (f := fun _ ↦ (1 : ℝ)) continuous_const]
  change (∫ _x₀ in a..b, (1 : ℝ)) = b - a
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- The point `Fin.cons x₀ xs` in the box of dimension `1`: `x₀ ∈ [a, b]`, and the empty tail
    is in the box of dimension `0`. -/
example (a b x₀ : ℝ) (h : x₀ ∈ Set.Icc a b) :
    (Fin.cons x₀ Fin.elim0 : Fin 1 → ℝ) ∈ boxSet 1 a b :=
  (cons_mem_boxSet_iff 0 a b x₀ Fin.elim0).mpr ⟨h, fun i _ ↦ Fin.elim0 i⟩
