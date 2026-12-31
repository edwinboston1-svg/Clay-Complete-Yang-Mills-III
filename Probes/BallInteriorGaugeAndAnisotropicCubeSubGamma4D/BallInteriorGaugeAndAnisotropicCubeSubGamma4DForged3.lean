/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

/-!
# Forged Control 3 for `Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D`

Staked in `STAKE_WAVE8_BIGS.md`: drops the Bernstein pole condition `t * λ₁ < 1` in the upper
sub-Gamma tail of `anisotropic_selfBounding_cube_subgamma_mgf` (`BIGS3b`). Must fail with
`errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4DForged3

open Set
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

theorem forged3_upper_subgamma_without_bernstein_pole
    (D : ℕ) {a b τ₀ lam₁ t : ℝ} (hlt : a < b) (hτ₀ : 0 ≤ τ₀) (hlam₁ : 0 < lam₁)
    {Q W f : (Fin D → ℝ) → ℝ} (hQ_nn : ∀ v : Fin D → ℝ, 0 ≤ Q v)
    (hW_c : Continuous W) (hf_c : Continuous f)
    (hf_nn : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) → 0 ≤ f z)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - (1 / 8 : ℝ) * Q (x - y))
    (hu_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |Real.sqrt (τ₀ ^ 2 + lam₁ * f x) - Real.sqrt (τ₀ ^ 2 + lam₁ * f y)| ≤
        (lam₁ / 2) * Real.sqrt (Q (x - y)))
    (ht0 : 0 ≤ t) :
    cubeBoltzmannExpect D a b W
      (fun x ↦ Real.exp (t * (f x - cubeBoltzmannExpect D a b W f))) ≤
      Real.exp (t ^ 2 * (τ₀ ^ 2 + lam₁ * cubeBoltzmannExpect D a b W f) / (1 - t * lam₁)) :=
  (anisotropic_selfBounding_cube_subgamma_mgf D hlt hτ₀ hlam₁ hQ_nn hW_c hf_c hf_nn
    hW_sc hu_lip).1 (t := t) ht0 ht0

end Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4DForged3
