/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleShellGoodEventSubGammaRiccati4D

/-!
# Forged control 1: `SSGR2a` missing `2 * √M_0` factor in `2 * √M_0 * r₁ ^ 4 ≤ C_sh * λ_0`

`ballCondExpect_subgaussian_of_exp_abs_increment` asks `2 * √M_0 * r₁ ^ 4 ≤ C_sh * λ_0` so that
the conditional Bernstein variance `2 * M_0 / λ_0 ^ 2` stays below `(1 / 2) * (C_sh / r₁ ^ 4) ^ 2`.
Countermodel at `r₁ = 1`, `C_sh = 1`, `λ_0 = 1`, `t = 1`, `M_0 = exp 4`: a symmetric `± 4`
increment `Δ` satisfies `E[exp(1 * |Δ|)] = exp 4 = M_0` and `r₁ ^ 4 ≤ C_sh * λ_0`, yet
`E[exp(1 * Δ)] = cosh 4 > exp(1 / 2)`.
-/
set_option autoImplicit false

namespace Aperanton.SingleShellGoodEventSubGammaRiccati4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.SingleShellGoodEventSubGammaRiccati4D

noncomputable section

theorem forged1_subgaussian_without_sqrt_m0_margin
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M]
    (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {M_0 C_sh lam₀ : ℝ} (hM0 : 1 ≤ M_0) (hC_sh : 0 < C_sh) (hlam₀ : 0 < lam₀)
    (hscale_bad : (r₁ : ℝ) ^ 4 ≤ C_sh * lam₀)
    (W : Link4D (cube4 M) → G)
    (hexp_abs : ballCondExpect G s β M r₂ z
      (fun U ↦ Real.exp (lam₀ * |ballIncrement G s β M r₁ r₂ z Φ U|)) W ≤ M_0)
    {t : ℝ} (ht : |t| * C_sh ≤ (r₁ : ℝ) ^ 4) :
    ballCondExpect G s β M r₂ z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ U)) W ≤
      Real.exp ((1 / 2 : ℝ) * (C_sh / (r₁ : ℝ) ^ 4) ^ 2 * t ^ 2) := by
  have h := ballCondExpect_subgaussian_of_exp_abs_increment G hs β (M := M) hr₁ hr z hΦ
    (M_0 := M_0) (C_sh := C_sh) (lam₀ := lam₀) hM0 hC_sh hlam₀
  exact h hscale_bad W hexp_abs (t := t) ht

end

end Aperanton.SingleShellGoodEventSubGammaRiccati4DForged1
