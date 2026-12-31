/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

/-!
# Forged Control 4 for `Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D`

Countermodel: at the `1 / 45` ceiling of `GSTR3e`, `swapDefect4D G (charPlaq G R) β₁ (2 * N)` can
equal `1 / 45 > 1 / 80`, requiring four `OSBC5f` doublings (`32 * N = 16 * (2 * N)`) to reach
`1 / 80`. Forges claiming `1 / 80` coldness directly at `2 * N` instead of `32 * N` in
`swapDefect4D_rung_of_eventually_rayleigh_stretch`. Must fail with 1 error and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D.Forged4

open Filter Set
open Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

theorem forged_cold_eightieth_without_sixteen_doublings
    (β₀ β₁ γ_dn γ_up S_max : ℝ) (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁)
    (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ 11 / 900)
    (N : ℕ) [instN : NeZero N] [inst2N : NeZero (2 * N)]
    (hA₀ : swapDefect4D SU3Group (charPlaq SU3Group su3FundRep) β₀ N ≤ 1 / 900)
    (hsub_ev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β₀ β₁,
      polyAxis0Defect SU3Group su3FundRep b K (2 * N) (slice4 N) ≤ 1 / 45 →
        2 * γ_dn * polyAxis0Defect SU3Group su3FundRep b K N (slice4 N) +
          γ_up * (1 / 45) ≤ S_max ∧
          GramSliceRayleighRates SU3Group (slice4 N) su3FundRep b K γ_dn γ_up) :
    swapDefect4D SU3Group (charPlaq SU3Group su3FundRep) β₁ (2 * N) ≤ 1 / 80 := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i5 : T2Space SU3Group := inferInstance
  let i6 : SecondCountableTopology SU3Group := inferInstance
  let i7 : MeasurableSpace SU3Group := inferInstance
  let i8 : BorelSpace SU3Group := inferInstance
  exact (@swapDefect4D_rung_of_eventually_rayleigh_stretch SU3Group i1 i2 i3 i4 i5 i6 i7 i8
    3 su3FundRep β₀ β₁ γ_dn γ_up S_max hβ₀ hβ hγ_dn hγ_up hS hstep N instN inst2N hA₀ hsub_ev).2

end Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D.Forged4
