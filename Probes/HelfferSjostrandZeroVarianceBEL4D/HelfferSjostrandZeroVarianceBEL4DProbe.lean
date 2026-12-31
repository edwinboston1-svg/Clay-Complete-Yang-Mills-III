/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HelfferSjostrandZeroVarianceBEL4D

/-!
# Positive Probe for `HelfferSjostrandZeroVarianceBEL4D` (`HSBL1`–`HSBL4`)

Exercises all four staked rows (`UNB §99`) across `HSBL1`–`HSBL4`, including the `SU(2)` Pauli
`-2 α` (`c_S = 1 / 8`) score contraction, exact `α = 1` zero-variance attainment, single-solve
adjoint-state identity, and variational equivalence on `linkHaar4D (SUNGroup 3) (fun _ ↦ 2)`.
-/

set_option autoImplicit false

namespace Aperanton.HelfferSjostrandZeroVarianceBEL4DProbe

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.HelfferSjostrandZeroVarianceBEL4D

theorem probe_hsbl12_hodge_and_pauli_contraction (α A : ℝ) :
    let idR : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    let f₂ : ℝ := (1 / 2 : ℝ) * inner ℝ A (idR A)
    let gradS₂ : ℝ := (2 * (1 / 8 : ℝ)) • idR (idR A)
    f₂ + inner ℝ (helfferSjostrandShift1Loop (1 / 8 : ℝ) idR idR α A) gradS₂ =
      (1 - α) * f₂ ∧
    helfferSjostrandShift1Loop (1 / 8 : ℝ) idR idR α A =
      (-2 * α) • idR (idR A) := by
  let idR : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let zR : ℝ →ₗ[ℝ] ℝ := 0
  have h := helfferSjostrand_oneLoop_score_contraction (E₁ := ℝ) (E₀ := ℝ) (E₂ := ℝ)
    idR idR zR zR
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [zR]) (fun _ ↦ rfl)
    idR (fun _ ↦ by simp [idR, zR])
    idR (fun _ ↦ rfl)
    (c_S := (1 / 8 : ℝ)) (by norm_num) α A
  exact ⟨h.2.1, h.2.2.2.1⟩

theorem probe_hsbl3_adjoint_and_u1_foil (v g db dg α c₀ A : ℝ) :
    inner ℝ db g + inner ℝ v dg =
      inner ℝ (db - (0 : ℝ →ₗ[ℝ] ℝ) v) g + inner ℝ v dg ∧
    helfferSjostrandShift1Loop (1 / 8 : ℝ) (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 0 α A = 0 ∧
    c₀ + (1 - α) ^ 2 * (0 : ℝ) = c₀ := by
  have ha := adjointState_directionalDeriv_identity (E₁ := ℝ)
    LinearMap.id 0 (fun _ _ ↦ by simp) v g g db db dg rfl (by simp)
  have hu := helfferSjostrand_gaugeEquivariant_and_abelianFoil (E₁ := ℝ)
  exact ⟨ha.2, (hu.2 LinearMap.id (1 / 8 : ℝ) α c₀ A).1,
    (hu.2 LinearMap.id (1 / 8 : ℝ) α c₀ A).2⟩

theorem probe_hsbl4_su3_haar_variational_and_candor (κ : ℝ) :
    let μ := linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)
    0 < (∫ _U : Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3, (1 : ℝ) ∂μ) ∧
    (κ = κ ↔ (fun _U : Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3 ↦ (0 : ℝ)) =ᵐ[μ]
      (fun _ ↦ (∫ _U, (0 : ℝ) * 1 ∂μ) / (∫ _U, (1 : ℝ) ∂μ))) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have hv := interiorFieldDeformation_variational_minU_iff_zeroVar
    (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2))
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))
    (fun _ ↦ zero_lt_one) (integrable_const (1 : ℝ))
    (by
      have heq :
          (fun _U : Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3 ↦
            ((0 : ℝ) - (∫ _U', (0 : ℝ) * 1 ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) /
              (∫ _U', (1 : ℝ) ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2))) ^ 2 * 1) =
          fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp
      rw [heq]
      exact integrable_const (0 : ℝ))
    (κ := κ) (U_V := κ) (by simp)
  exact ⟨hv.1, hv.2.2.2.2, hsbl_candor_fence_4D.2.1⟩

end Aperanton.HelfferSjostrandZeroVarianceBEL4DProbe
