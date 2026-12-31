import Aperanton.LocalLipschitzL2PoincareOnBox4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.LocalLipschitzL2PoincareOnBox4D

/- FORGED CONTROL. A false claim that must be rejected: the variance is claimed to be at most
   the mean of the squared local slope over TWICE the modulus. -/
example {D : ℕ} {a b κ M BF : ℝ} (hlt : a < b) (hκ : 0 < κ)
    {V F Γ : (Fin D → ℝ) → ℝ} (hV : Continuous V) (hF : Continuous F) (hΓ : Continuous Γ)
    (hΓ0 : ∀ x, 0 ≤ Γ x)
    (hV_sc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      V (fun i ↦ (x i + y i) / 2) ≤
        (V x + V y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hloc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |F x - F y| ≤ Real.sqrt (Γ x) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) +
        M * ∑ i : Fin D, (x i - y i) ^ 2)
    (hFb : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |F x| ≤ BF) :
    boxProbExpect D a b V (fun x ↦ F x ^ 2) - (boxProbExpect D a b V F) ^ 2 ≤
      boxProbExpect D a b V Γ / (2 * κ) :=
  boxProbExpect_variance_le_of_local_lipschitz hlt hκ hV hF hΓ hΓ0 hV_sc hloc hFb
