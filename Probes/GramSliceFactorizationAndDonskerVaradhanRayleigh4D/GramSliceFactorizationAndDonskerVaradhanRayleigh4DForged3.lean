/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

/-!
# Forged Control 3 for `Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D`

Countermodel: for a fair Bernoulli coin (`S = ±1`, `σ = 1`) tilted by `η` as `η → 0`, `|E_p[S] -
E_q[S]| = tanh(η) ≈ η` while `D_KL(p ‖ q) ≈ η^2 / 2`, so `√(2 * D_KL) ≈ η` is sharp and `√D_KL ≈
η / √2` fails. Forges dropping the factor `2` inside `Real.sqrt (2 * densityKL μ p₁ q)` in
`GSFD2c`. Must fail with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D.Forged3

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

theorem forged_drop_two_in_sqrt_kl
    (p₁ p₀ q S : SU3Group → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hp₁ : Continuous p₁) (hp₁_nn : ∀ g, 0 ≤ p₁ g)
    (hp₁_int : ∫ g, p₁ g ∂(probHaar SU3Group) = 1)
    (hp₀ : Continuous p₀) (hp₀_nn : ∀ g, 0 ≤ p₀ g)
    (hp₀_int : ∫ g, p₀ g ∂(probHaar SU3Group) = 1)
    (hq : Continuous q) (hq_pos : ∀ g, 0 < q g)
    (hq_int : ∫ g, q g ∂(probHaar SU3Group) = 1)
    (hS : Continuous S)
    (hsubg : ∀ η : ℝ,
      Real.log (∫ g, Real.exp (η * (S g - ∫ z, S z * q z ∂(probHaar SU3Group))) *
        q g ∂(probHaar SU3Group)) ≤ σ ^ 2 * η ^ 2 / 2) :
    |(∫ g, S g * p₁ g ∂(probHaar SU3Group)) - (∫ g, S g * q g ∂(probHaar SU3Group))| ≤
      σ * Real.sqrt (densityKL (probHaar SU3Group) p₁ q) := by
  let i1 : TopologicalSpace SU3Group := inferInstance
  let i2 : CompactSpace SU3Group := inferInstance
  let i3 : MeasurableSpace SU3Group := inferInstance
  let i4 : OpensMeasurableSpace SU3Group := inferInstance
  let i5 : IsFiniteMeasure (probHaar SU3Group) := inferInstance
  exact (@subgaussian_donsker_varadhan_sqrt_kl_and_gap_bound SU3Group i1 i2 i3 i4
    (probHaar SU3Group) i5 p₁ p₀ q S σ hσ hp₁ hp₁_nn hp₁_int hp₀ hp₀_nn hp₀_int
    hq hq_pos hq_int hS hsubg).1

end Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D.Forged3
