import Aperanton.VarianceUnderAGeneralMidpointModulusAndFormLowerSideOfStiffness4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.VarianceUnderAGeneralMidpointModulusAndFormLowerSideOfStiffness4D

/- PROBE. Known answers of the variance bound under a general midpoint modulus.
   (1) A constant function is `0`-Lipschitz in every modulus: its variance is at most `0`.
   (2) The Euclidean modulus `κ |x − y|²` is an instance: it is not negative.
   (3) Maurey's product at `t = 0` reads `E[1] E[1] ≤ exp 0`.
   (4) With the Euclidean modulus the lower side of the stiffness is the scalar statement of
       root 984: the hypothesis of that statement gives the hypotheses of this one. -/

example {a b : ℝ} (hlt : a < b) {D : ℕ} {W : (Fin D → ℝ) → ℝ}
    {q : (Fin D → ℝ) → (Fin D → ℝ) → ℝ} (hW : Continuous W) (c : ℝ)
    (hq : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      0 ≤ q x y)
    (hsc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - q x y / 8) :
    boxProbExpect D a b W (fun _ ↦ c ^ 2) - (boxProbExpect D a b W (fun _ ↦ c)) ^ 2 ≤
      (0 : ℝ) ^ 2 :=
  boxProbExpect_variance_le_of_general_modulus hlt hW continuous_const hq hsc
    (fun x y _ _ ↦ by simp)

example {D : ℕ} {κ : ℝ} (hκ : 0 < κ) (x y : Fin D → ℝ) :
    0 ≤ κ * ∑ i : Fin D, (x i - y i) ^ 2 :=
  mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

example {a b : ℝ} (hlt : a < b) {D : ℕ} {L : ℝ} {W f : (Fin D → ℝ) → ℝ}
    {q : (Fin D → ℝ) → (Fin D → ℝ) → ℝ} (hW : Continuous W) (hf : Continuous f)
    (hq : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      0 ≤ q x y)
    (hsc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - q x y / 8)
    (hlip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L * Real.sqrt (q x y)) :
    boxProbExpect D a b W (fun x ↦ Real.exp (0 * f x)) *
        boxProbExpect D a b W (fun x ↦ Real.exp (-(0 * f x))) ≤
      Real.exp (L ^ 2 * (0 : ℝ) ^ 2) :=
  maurey_box_product_of_general_modulus hlt hW hf hq hsc hlip 0

example {a b : ℝ} (hlt : a < b) {D m : ℕ} {W : (Fin D → ℝ) → ℝ}
    {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W) (hB : ∀ j, Continuous (B j)) (α : ℝ)
    (y c : Fin m → ℝ) (t : ℝ) {κ L : ℝ} (hκ : 0 < κ)
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      blockKernelPotential W B α y c t (fun i ↦ (x i + x' i) / 2) ≤
        (blockKernelPotential W B α y c t x + blockKernelPotential W B α y c t x') / 2 -
          (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hlip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |blockVariable B c x - blockVariable B c x'| ≤
        L * Real.sqrt (κ * ∑ i : Fin D, (x i - x' i) ^ 2)) :
    α * ∑ j : Fin m, c j ^ 2 - α ^ 2 * L ^ 2 ≤
      α * ∑ j : Fin m, c j ^ 2 -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) :=
  blockKernel_stiffness_lower_of_general_modulus hlt hW hB α y c t
    (q := fun x x' ↦ κ * ∑ i : Fin D, (x i - x' i) ^ 2)
    (fun x x' _ _ ↦ mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun x x' hx hx' ↦ by
      have h := hsc x x' hx hx'
      linarith)
    hlip
