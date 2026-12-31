/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelOSReconstruction4D

/-!
# Negative Control G2 for `Aperanton.MultiChannelOSReconstruction4D`

Weakens `0 < Δ` to `0 ≤ Δ` in `poincareTubeOp_laws_and_cp10`.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelOSReconstruction4DForged2

open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LorentzForwardTube4D Aperanton.MultiChannelOSReconstruction4D

theorem forged_mcor_g2
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Ω : K) (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    {Δ : ℝ} (hΔ_bad : 0 ≤ Δ)
    (hcone : ∀ v : K,
      bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v (ClosedForwardCone4D)ᶜ = 0)
    (hshell : ∀ v : K, ⟪Ω, v⟫_ℂ = 0 →
      bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v (PositiveMassShell4D Δ)ᶜ = 0) :
    ∀ x : Spacetime4, poincareTubeOp U hU_unit hU_trans_cont x 0 = U ⟨x, 1⟩ :=
  (poincareTubeOp_laws_and_cp10 Ω U hU_one hU_mul hU_unit hU_trans_cont hΔ_bad hcone hshell).1

end Aperanton.MultiChannelOSReconstruction4DForged2
