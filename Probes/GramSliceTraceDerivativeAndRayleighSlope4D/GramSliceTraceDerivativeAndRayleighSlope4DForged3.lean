/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

/-!
# Forged Control 3 for `Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D`

Countermodel: at `β = 0` and degree `K = 1`, `polyModeFn` carries `Real.sqrt β`, which has infinite
right slope at `β = 0` and is NOT differentiable at `β = 0`. Forges weakening `(hβ : 0 < β)` to
`(hβ : 0 ≤ β)` in `hasDerivAt_gramSlice_entry` (`GSTR3a`). Must fail with 1 error and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D.Forged3

open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

theorem forged_gramSlice_deriv_at_nonneg_beta
    (M : Fin 3 → ℕ) [instM : ∀ a, NeZero (M a)] (K : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    (gramSliceDeriv SU3Group M su3FundRep β (K := K)).IsHermitian ∧
    ∀ Γ Δ : SliceMode M 3 K,
      HasDerivAt (fun b ↦ gramSlice SU3Group M su3FundRep b (K := K) Γ Δ)
        (gramSliceDeriv SU3Group M su3FundRep β (K := K) Γ Δ) β := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i5 : SecondCountableTopology SU3Group := inferInstance
  let i6 : MeasurableSpace SU3Group := inferInstance
  let i7 : BorelSpace SU3Group := inferInstance
  exact @hasDerivAt_gramSlice_entry SU3Group i1 i2 i3 i4 i5 i6 i7 M instM 3 K su3FundRep β hβ

end Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D.Forged3
