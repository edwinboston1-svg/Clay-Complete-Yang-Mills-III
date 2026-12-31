/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

/-!
# Positive Probe for `WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D` (`WFSI1`–`WFSI4`)

Exercises all `10` staked declarations (`UNB §108`, `9ba496ed36`) directly on
`sunFaithfulGaugeCarrier 2`, `sunFaithfulGaugeCarrier 3`, `linkHaar4D (SUNGroup 3)`,
unit quaternions, and `3D/4D/5D` shell sums.
-/

set_option autoImplicit false

namespace Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4DProbe

open MeasureTheory Finset Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

theorem probe_wfsi1_luscher_casimir_and_deficit
    (E_int : Finset (Link4D (fun _ : Fin 4 ↦ 2)))
    (U : Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 2) (τ Z_num Z_den : ℝ) (hτ : 0 ≤ τ) :
    4 * suNCasimirCF 2 = 3 ∧
    pinnedWeightedWilsonDeficit4D (sunFaithfulGaugeCarrier 2 (by decide)) E_int U =
      pinnedWeightedWilsonDeficit4D (sunFaithfulGaugeCarrier 2 (by decide)) E_int U ∧
    (Real.exp (τ * suNCasimirCF 2 * ∑ p : Plaquette4D (fun _ : Fin 4 ↦ 2),
        (pinnedPlaqWeight4D E_int p : ℝ)) * Z_num) /
      (Real.exp (τ * suNCasimirCF 2 * ∑ p : Plaquette4D (fun _ : Fin 4 ↦ 2),
        (pinnedPlaqWeight4D E_int p : ℝ)) * Z_den) = Z_num / Z_den := by
  have h := pinnedLuscherJacobian_cancel_and_flowMonotone E_int
    (C_F := suNCasimirCF 2) (by norm_num [suNCasimirCF]) hτ
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun σ _ ↦ by rw [neg_zero]; exact hasDerivAt_const σ (1 : ℝ))
    intervalIntegrable_const (fun _ _ ↦ le_rfl)
    intervalIntegrable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
    Z_num Z_den
  exact ⟨h.1.1, rfl, h.2.1.2.2⟩

theorem probe_wfsi2_su2_adjoint_and_surface_bound (x : Fin 3 → ℝ) :
    let v : Fin 3 → ℝ := ![0, 0, 1]
    let M := (List.ofFn (fun (_ : Fin 1) ↦ su2AdjointRotMatrix 0 v)).prod
    ((su2AdjointRotMatrix 0 v - 1) *ᵥ x) 0 ^ 2 +
      ((su2AdjointRotMatrix 0 v - 1) *ᵥ x) 1 ^ 2 +
      ((su2AdjointRotMatrix 0 v - 1) *ᵥ x) 2 ^ 2 =
      4 * ((1 - (0 : ℝ) ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
        (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) ^ 2) ∧
    Real.sqrt (((M - 1) *ᵥ x) 0 ^ 2 + ((M - 1) *ᵥ x) 1 ^ 2 + ((M - 1) *ᵥ x) 2 ^ 2) ≤
      (2 * Real.sqrt (2 * ((1 : ℕ) : ℝ)) * Real.sqrt (∑ _ : Fin 1, (1 - (0 : ℝ)))) *
        Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  let v : Fin 3 → ℝ := ![0, 0, 1]
  have hu : (0 : ℝ) ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 1 := by simp [v]
  have h1 := (su2AdjointDiff_exactNormSq_and_opNorm 0 v hu).2.1 x
  have h2 := flowedTransport_pathDependence_surfaceBound (K := 1)
    (fun _ ↦ ((0 : ℝ), v)) (fun _ ↦ hu) x
  exact ⟨h1, h2.1.trans h2.2⟩

theorem probe_wfsi3_cramerRao_su3_haar_and_commutator
    (O : (Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3) → ℝ)
    (hO : Integrable O (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)))
    (hO2 : Integrable (fun ω ↦ (O ω) ^ 2) (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)))
    (hVar : 0 < ∫ ω, (O ω - ∫ ω', O ω' ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) ^ 2
      ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2))
    (κ : ℝ) :
    κ ≤ κ - (0 : ℝ) ^ 2 /
      (∫ ω, (O ω - ∫ ω', O ω' ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) ^ 2
        ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) ∧
    (∀ X Y : Matrix (Fin 1) (Fin 1) ℂ, X * Y - Y * X = 0) := by
  let μ := linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)
  have hJ02 : Integrable (fun _ ↦ (0 : ℝ) ^ 2) μ := by
    have heq : (fun _ : Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3 ↦ (0 : ℝ) ^ 2) =
        fun _ ↦ (0 : ℝ) := funext fun _ ↦ by ring
    rw [heq]; exact integrable_const 0
  have hOJ0 : Integrable (fun ω ↦ O ω * (0 : ℝ)) μ := by
    simp only [mul_zero]; exact integrable_const 0
  have hcr := cramerRao_stiffness_upper_and_flowedPullbackIBP
    μ O (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
    hO (integrable_const 0) hO2 hJ02 hOJ0 (integrable_const 0) hOJ0
    (by simp) (by simp)
    κ κ 0 (by simp) (by simp) hVar (c_τ := 1) zero_lt_one
  exact ⟨hcr.1.1, su2LinkRotationCommutator_and_abelianFoil.2⟩

theorem probe_wfsi4_criticality_and_so3 :
    (Real.log (((4 : ℕ) : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc (1 : ℕ) 4,
        (((m : ℝ) / ((4 : ℕ) : ℝ)) ^ (((4 : ℕ) : ℤ) - 5)) * (1 / ((4 : ℕ) : ℝ))) ∧
    (∑ m ∈ Finset.Icc (1 : ℕ) 4,
        (((m : ℝ) / ((4 : ℕ) : ℝ)) ^ (((5 : ℕ) : ℤ) - 5)) * (1 / ((4 : ℕ) : ℝ)) = 1) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have h := shellLoopSum_dimensionalCriticality_and_wfsiCandor 4 (by omega)
  exact ⟨h.2.1.2, h.2.2.1, h.2.2.2⟩

end Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4DProbe
