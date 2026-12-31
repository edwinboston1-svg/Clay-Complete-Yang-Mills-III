/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D

/-!
# Positive KATs & Axiom Audit for `SU2HaarLieIBPCasimirAndWittenStein4D`
-/

set_option autoImplicit false

namespace Aperanton.SU2HaarLieIBPProbe

open MeasureTheory Matrix
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D

/-- `K1`: Concrete check of `su2SpinHalfTrace_casimir_eq_neg_three` at `M = 1, u = 1`:
    `su2SpinHalfTrace 1 1 = 2`, full `SU(2)` Casimir sum = `-6`, Cartan `U(1)` (`a = 2`) = `-2`. -/
theorem kat1_casimir_neg_six_vs_cartan_neg_two :
    su2SpinHalfTrace (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : SU2Group) = 2 ∧
    (∑ a : Fin 3,
      deriv (fun s ↦ su2SpinHalfLie1 1 a ((1 : SU2Group) * su2PauliRot a s)) 0) = -6 ∧
    deriv (fun s ↦ su2SpinHalfLie1 1 2 ((1 : SU2Group) * su2PauliRot 2 s)) 0 = -2 := by
  have htr : su2SpinHalfTrace (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : SU2Group) = 2 := by
    unfold su2SpinHalfTrace
    change (Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1)).re = 2
    simp [Matrix.trace]
  obtain ⟨hcas, hcart⟩ :=
    su2SpinHalfTrace_casimir_eq_neg_three (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : SU2Group)
  rw [htr] at hcas hcart
  exact ⟨htr, by linarith, by linarith⟩

/-- `K2`: Concrete `probHaar SU2Group` free-link gradient-squared identity at `M = 1`. -/
theorem kat2_probHaar_grad_sq_eq_three :
    (∫ u : SU2Group, (∑ a : Fin 3, (su2SpinHalfLie1 1 a u) ^ 2) ∂(probHaar SU2Group)) =
      3 * ∫ u : SU2Group, (su2SpinHalfTrace 1 u) ^ 2 ∂(probHaar SU2Group) :=
  (probHaar_su2SpinHalf_grad_sq_eq_three_sq (1 : Matrix (Fin 2) (Fin 2) ℂ)).2

/-- `K3`: Concrete `(2, 2, 2, 2)` torus instantiation of `su2_wilsonBoltzmann4D_witten_stein_ibp`
    at `β = 2` for constant observable `f = 1` and constant vector field `W = 1`
    (verifying exact expectation vanishing of `su2WilsonSteinScore 2 (fun _ _ _ ↦ 1)`!). -/
theorem kat3_cube2_wilson_score_mean_zero :
    let N2 : Fin 4 → ℕ := fun _ ↦ 2
    let s₀ := charPlaq SU2Group su2FundRep
    (∫ U : Link4D N2 → SU2Group,
        wilsonBoltzmann4D s₀ 2 U *
          (1 * su2WilsonSteinScore (N := N2) 2 (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ 0) U)
        ∂(linkHaar4D SU2Group N2)) = 0 := by
  intro N2 s₀
  have hibp := su2_wilsonBoltzmann4D_witten_stein_ibp (N := N2) 2
    (fun _ ↦ (1 : ℝ)) (fun _ _ _ _ ↦ (0 : ℝ))
    (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ _ ↦ (0 : ℝ))
    continuous_const (fun _ _ ↦ continuous_const)
    (fun _ _ ↦ continuous_const) (fun _ _ ↦ continuous_const)
    (fun _ _ s _ ↦ hasDerivAt_const s (1 : ℝ))
    (fun _ _ s _ ↦ hasDerivAt_const s (1 : ℝ))
  dsimp only [] at hibp
  simpa using hibp


end Aperanton.SU2HaarLieIBPProbe
