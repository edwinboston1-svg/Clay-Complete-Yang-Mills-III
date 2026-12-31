import Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FineFibreGaussianShift4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

/- PROBE. Known answers of the lift law under the Haar measure of the links.
   (1) The right move by the unit configuration moves nothing.
   (2) The fibre mean of a constant is the constant.
   (3) The potential `c sin τ` (the same at every configuration), ANY curve of right moves with
       `γ 0 = 1`: the free energy has at `t` the derivative `c cos t`.
   (4) A potential that does not depend on the time: the fibre mean of its derivative along
       any curve of right moves is `0` (here the derivative data are those of a constant
       potential). -/

example {G : Type*} [Group G] {N : Fin 4 → ℕ} (U : Link4D N → G) :
    configRightMul (fun _ ↦ (1 : G)) U = U := configRightMul_one U

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ) :
    haarFibreMean Φ (fun _ ↦ (7 : ℝ)) = 7 := haarFibreMean_const hΦ 7

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (γ : ℝ → Link4D N → G)
    (hγ0 : γ 0 = fun _ ↦ (1 : G)) (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ haarFreeEnergy (fun _ : Link4D N → G ↦ c * Real.sin τ))
      (c * Real.cos t) t := by
  have hT0 : ∀ U : Link4D N → G, configRightMul (γ 0) U = U := fun U ↦ by
    rw [hγ0, configRightMul_one]
  have hd : ∀ (k : ℝ) (U : Link4D N → G),
      HasDerivAt (fun h : ℝ ↦ movedAlong (fun (τ : ℝ) (_ : Link4D N → G) ↦ c * Real.sin τ)
        (fun r ↦ configRightMul (γ r)) t h U) (c * Real.cos (t + k)) k := by
    intro k U
    have h1 : HasDerivAt (fun h : ℝ ↦ t + h) 1 k := (hasDerivAt_id k).const_add t
    have h2 := (h1.sin).const_mul c
    simpa [movedAlong] using h2
  have hb : ∀ x : ℝ, |c * Real.sin x| ≤ |c| := fun x ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_sin_le_one x)
  have hb' : ∀ x : ℝ, |c * Real.cos x| ≤ |c| := fun x ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_cos_le_one x)
  have h := hasDerivAt_haarFreeEnergy_lift
    (Φ := fun (τ : ℝ) (_ : Link4D N → G) ↦ c * Real.sin τ)
    (T := fun r ↦ configRightMul (γ r)) (fun r ↦ continuous_configRightMul (γ r))
    (fun r ↦ measurePreserving_configRightMul_linkHaar4D (γ r)) hT0
    (fun _ ↦ continuous_const)
    (Ψ₁ := fun (k : ℝ) (_ : Link4D N → G) ↦ c * Real.cos (t + k)) (fun _ ↦ continuous_const)
    (C0 := |c|) (C1 := |c|) (fun τ _ ↦ hb τ) (fun k _ ↦ hb' (t + k)) t hd
  have hval : haarFibreMean (fun _ : Link4D N → G ↦ c * Real.sin t)
      (fun _ : Link4D N → G ↦ c * Real.cos (t + 0)) = c * Real.cos t := by
    rw [haarFibreMean_const continuous_const, add_zero]
  exact h.congr_deriv hval

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (γ : ℝ → Link4D N → G)
    (hγ0 : γ 0 = fun _ ↦ (1 : G)) (c : ℝ) :
    haarFibreMean (fun _ : Link4D N → G ↦ c) (fun _ : Link4D N → G ↦ (0 : ℝ)) = 0 := by
  have hT0 : ∀ U : Link4D N → G, configRightMul (γ 0) U = U := fun U ↦ by
    rw [hγ0, configRightMul_one]
  exact haarFibreMean_flowDerivative_eq_zero (T := fun r ↦ configRightMul (γ r))
    (fun r ↦ continuous_configRightMul (γ r))
    (fun r ↦ measurePreserving_configRightMul_linkHaar4D (γ r)) hT0
    (φ := fun _ ↦ c) continuous_const
    (D := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ continuous_const) (C1 := 0)
    (fun _ _ ↦ by simp) (fun k _ ↦ hasDerivAt_const k c)
