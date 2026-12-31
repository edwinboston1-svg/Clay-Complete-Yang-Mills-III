/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelOSReconstruction4D

/-!
# Negative Control G3 for `Aperanton.MultiChannelOSReconstruction4D`

Breaks translation equivariance `U ⟨a, 1⟩ (iotaCore ψ) = iotaCore (U₀ ⟨2 • a, 1⟩ ψ)` in
`poincareTubeOp_intertwines_isometry`.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelOSReconstruction4DForged3

open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.MultiChannelOSReconstruction4D

theorem forged_mcor_g3
    {H₀ K : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U₀ : PoincareProper4D → (H₀ →L[ℂ] H₀))
    (hU₀_unit : ∀ (g : PoincareProper4D) (φ ψ : H₀), ⟪U₀ g φ, U₀ g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU₀_cont : ∀ ψ : H₀, Continuous (fun a : Spacetime4 ↦ U₀ ⟨a, 1⟩ ψ))
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (iotaCore : H₀ →ₗᵢ[ℂ] K)
    (h_bad : ∀ (a : Spacetime4) (ψ : H₀),
      U ⟨a, 1⟩ (iotaCore ψ) = iotaCore (U₀ ⟨(2 : ℝ) • a, 1⟩ ψ))
    (x y : Spacetime4) (ψ : H₀) :
    poincareTubeOp U hU_unit hU_cont x y (iotaCore ψ) =
      iotaCore (poincareTubeOp U₀ hU₀_unit hU₀_cont x y ψ) :=
  poincareTubeOp_intertwines_isometry U₀ hU₀_unit hU₀_cont U hU_unit hU_cont iotaCore h_bad x y ψ

end Aperanton.MultiChannelOSReconstruction4DForged3
