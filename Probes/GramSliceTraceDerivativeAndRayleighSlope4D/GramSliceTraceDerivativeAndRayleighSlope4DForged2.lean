/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

/-!
# Forged Control 2 for `Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D`

Countermodel: for `T(b) = diag(4, e^b)` at `b = 0` (`λ_0 = 4, λ_1 = 1, μ_0 = 0, μ_1 = 1, L = 1`),
`dD = (4 / (1 + 1/16)) * (1/16) * 1 - (4 / (1 + 1/256)) * (1/256) * 1 = 4/17 - 4/257 ≈ 0.2197`,
while `γ_dn = 1 / log 4`, `γ_up = 0`, and `1 * γ_dn * D_1(0) = (1 / log 4) * (2 log(5/4) -
log(17/16)) ≈ 0.2775` — wait: as `q = λ_1 / λ_0 → 0`, `dD ≈ 4 L q^{2L} γ_dn log(1/q)` whereas
`D_L ≈ 2 q^L`? At `q → 1` (`T(b) = diag(1, (1 - ε) e^b)`), `dD` approaches `2 * γ_dn * D_L` with
sharp constant `2`! Forges dropping the factor `2` on `2 * γ_dn` in `GSTR2b`. Must fail (`1/0/0`).
-/

set_option autoImplicit false

namespace Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D.Forged2

open Matrix
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

theorem forged_drop_two_on_gamma_dn
    (T : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T' : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ)
    (hderiv : ∀ i j : Fin 2, HasDerivAt (fun b ↦ T b i j) (T' i j) β)
    (hT : (T β).IsHermitian) (hnn : ∀ i : Fin 2, 0 ≤ hT.eigenvalues i)
    (i₀ : Fin 2) (hi₀ : 0 < hT.eigenvalues i₀)
    (htop : ∀ i : Fin 2, hT.eigenvalues i ≤ hT.eigenvalues i₀)
    (L : ℕ) (hL : 1 ≤ L) (γ_dn γ_up : ℝ) (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up)
    (hdn : ∀ i ∈ excitedPosModes hT i₀,
      rayleighDiag hT T' i / hT.eigenvalues i - rayleighDiag hT T' i₀ / hT.eigenvalues i₀ ≤
        γ_dn * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i))
    (hup : ∀ i ∈ excitedPosModes hT i₀,
      rayleighDiag hT T' i₀ / hT.eigenvalues i₀ - rayleighDiag hT T' i / hT.eigenvalues i ≤
        γ_up * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i)) :
    rayleighDefectDeriv hT T' i₀ L ≤
      γ_dn * tracePowDefect (T β) L + γ_up * tracePowDefect (T β) (2 * L) := by
  let i1 : RCLike ℝ := inferInstance
  let i2 : Fintype (Fin 2) := inferInstance
  let i3 : DecidableEq (Fin 2) := inferInstance
  exact (@rayleigh_renyiHalf_defect_deriv_le ℝ i1 (Fin 2) i2 i3
    T T' β hderiv hT hnn i₀ hi₀ htop L hL γ_dn γ_up hγ_dn hγ_up hdn hup).2.2

end Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D.Forged2
