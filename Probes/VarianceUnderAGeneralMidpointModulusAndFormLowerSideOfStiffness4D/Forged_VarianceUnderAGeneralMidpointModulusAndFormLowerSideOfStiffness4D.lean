import Aperanton.VarianceUnderAGeneralMidpointModulusAndFormLowerSideOfStiffness4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.VarianceUnderAGeneralMidpointModulusAndFormLowerSideOfStiffness4D

/- FORGED CONTROL. A false claim that must be rejected: the box variance of a function that is
   `L`-Lipschitz in the root of the modulus claimed to be at most HALF of `L²`. For a quadratic
   potential on a long box and a linear function the variance comes as near `L²` as wished. By
   the module's law the variance is at most `L²`. The statement that holds is taken from the
   module's law first; the false claim is then compared with it. -/
example {a b : ℝ} (hlt : a < b) {D : ℕ} {L : ℝ} {W f : (Fin D → ℝ) → ℝ}
    {q : (Fin D → ℝ) → (Fin D → ℝ) → ℝ} (hW : Continuous W) (hf : Continuous f)
    (hq : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      0 ≤ q x y)
    (hsc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - q x y / 8)
    (hlip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L * Real.sqrt (q x y)) :
    boxProbExpect D a b W (fun x ↦ f x ^ 2) - (boxProbExpect D a b W f) ^ 2 ≤ L ^ 2 / 2 := by
  have htrue := boxProbExpect_variance_le_of_general_modulus hlt hW hf hq hsc hlip
  exact htrue
