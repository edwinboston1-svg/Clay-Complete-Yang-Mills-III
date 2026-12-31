/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientMonopoleAndTwistDecoupling4D

/-!
# Control `Forged4` for `Aperanton.QuotientMonopoleAndTwistDecoupling4D`

Bends the sector-probability normalization `∑ f : ι, p m f = 1` of
`boundary_twist_convex_decoupling_and_cov_collapse` to `hp_bad : ∀ m : ℕ, ∑ f : ι, p m f = 0`.
Lean must refuse the argument `hp_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientMonopoleAndTwistDecoupling4DForged4

open Filter Topology
open Aperanton.QuotientMonopoleAndTwistDecoupling4D

theorem forged4_boundary_twist_decoupling_with_zero_prob_sum
    {ι : Type*} [iFin : Fintype ι] (f₀ : ι)
    (N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (p mF mH : ℕ → ι → ℝ)
    (hp_nn : ∀ (m : ℕ) (f : ι), 0 ≤ p m f)
    (hp_bad : ∀ m : ℕ, ∑ f : ι, p m f = 0)
    {C_F C_H : ℝ} (hCF : 0 ≤ C_F) (hCH : 0 ≤ C_H)
    (hsec_F : ∀ (m : ℕ) (f : ι),
      |mF m f - mF m f₀| ≤ C_F * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4)))
    (hsec_H : ∀ (m : ℕ) (f : ι),
      |mH m f - mH m f₀| ≤ C_H * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4))) :
    ∀ m : ℕ,
      |(∑ f : ι, p m f * mF m f) - mF m f₀| ≤
        C_F * Real.exp (-Δ * ((N_lat m : ℝ) * a_lat m / 4)) :=
  (@boundary_twist_convex_decoupling_and_cov_collapse ι iFin f₀ N_lat a_lat hIR Δ hΔ p mF mH
    hp_nn hp_bad C_F C_H hCF hCH hsec_F hsec_H).1

end Aperanton.QuotientMonopoleAndTwistDecoupling4DForged4
