import Aperanton.LocalLipschitzL2PoincareOnBox4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LocalLipschitzL2PoincareOnBox4D

/-- The known answer with a constant slope: with `Γ = L^2` and `M = 0` the bound is the sharp
    variance bound `L^2 / κ` of an `L`-Lipschitz function. -/
example {D : ℕ} {a b κ L BF : ℝ} (hlt : a < b) (hκ : 0 < κ) (hL : 0 ≤ L)
    {V F : (Fin D → ℝ) → ℝ} (hV : Continuous V) (hF : Continuous F)
    (hV_sc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      V (fun i ↦ (x i + y i) / 2) ≤
        (V x + V y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hlip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |F x - F y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hFb : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |F x| ≤ BF) :
    boxProbExpect D a b V (fun x ↦ F x ^ 2) - (boxProbExpect D a b V F) ^ 2 ≤ L ^ 2 / κ := by
  have h := boxProbExpect_variance_le_of_local_lipschitz (M := 0) (Γ := fun _ ↦ L ^ 2) hlt hκ
    hV hF continuous_const (fun _ ↦ sq_nonneg L) hV_sc
    (fun x y hx hy ↦ by
      have h1 := hlip x y hx hy
      have e : Real.sqrt (L ^ 2) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) +
          0 * ∑ i : Fin D, (x i - y i) ^ 2 =
          L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
        rw [Real.sqrt_sq hL, zero_mul, add_zero]
      exact h1.trans (le_of_eq e.symm)) hFb
  rwa [boxProbExpect_const hlt hV (L ^ 2)] at h

/-- The known answer for a constant function: its slope is zero and its variance is at most
    zero. -/
example {D : ℕ} {a b κ : ℝ} (hlt : a < b) (hκ : 0 < κ) {V : (Fin D → ℝ) → ℝ}
    (hV : Continuous V)
    (hV_sc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      V (fun i ↦ (x i + y i) / 2) ≤
        (V x + V y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (c : ℝ) :
    boxProbExpect D a b V (fun _ ↦ c ^ 2) - (boxProbExpect D a b V (fun _ ↦ c)) ^ 2 ≤ 0 := by
  have h := boxProbExpect_variance_le_of_local_lipschitz (M := 0) (BF := |c|)
    (F := fun _ ↦ c) (Γ := fun _ ↦ 0) hlt hκ hV continuous_const continuous_const
    (fun _ ↦ le_refl 0) hV_sc (fun x y _ _ ↦ by simp) (fun x _ ↦ le_refl _)
  rwa [boxProbExpect_const hlt hV (0 : ℝ), zero_div] at h

/-- The square root of a product of two exponentials, at zero. -/
example : Real.sqrt (Real.exp 0 * Real.exp 0) = 1 := by
  rw [sqrt_exp_mul_exp]
  norm_num
