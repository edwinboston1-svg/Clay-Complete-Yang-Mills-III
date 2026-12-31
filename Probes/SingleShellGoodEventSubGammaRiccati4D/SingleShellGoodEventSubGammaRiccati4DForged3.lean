/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleShellGoodEventSubGammaRiccati4D

/-!
# Forged control 3: `SSGR1e` with `1 * t` instead of `2 * t` in `coleHopfRiccatiStep`

`ballCondExpect_coleHopfRiccati_step_le` asks the doubled-tilt `2 * t` bound on `ballIncrement` so
that conditional Cauchy–Schwarz splits `exp (t * Δ + V_prev)` into `(E[exp (2 * t * Δ)]) ^ (1 / 2)`
and `(E[exp (2 * V_prev)]) ^ (1 / 2)`. Countermodel at `V_prev = t * Δ`, `Φ_cost = 0`:
`E[exp (2 * t * Δ)]` exceeds `exp ((1 / 2) * σ ^ 2 * t ^ 2) * (E[exp (2 * t * Δ)]) ^ (1 / 2)` for
Gaussian `Δ ~ N(0, σ ^ 2)` (`exp (2 * σ ^ 2 * t ^ 2) > exp ((3 / 2) * σ ^ 2 * t ^ 2)`).
-/
set_option autoImplicit false

namespace Aperanton.SingleShellGoodEventSubGammaRiccati4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.SingleShellGoodEventSubGammaRiccati4D

noncomputable section

theorem forged3_colehopf_without_cauchy_schwarz_doubling
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ Φ_cost V_prev : (Link4D (cube4 M) → G) → ℝ}
    (hΦ : Continuous Φ) (hV_prev : Continuous V_prev)
    {C_sh t : ℝ} (W : Link4D (cube4 M) → G)
    (hinc_bad : ballCondExpect G s β M (2 * r) z
      (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ U)) W ≤
        Real.exp ((C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 + 2 * Φ_cost W)) :
    ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ U + V_prev U)) W ≤
      Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
        coleHopfRiccatiStep G s β M (2 * r) z Φ_cost V_prev W) := by
  have h := ballCondExpect_coleHopfRiccati_step_le G hs β (M := M) (r := r) z
    (Φ := Φ) (Φ_cost := Φ_cost) (V_prev := V_prev) hΦ hV_prev (C_sh := C_sh) (t := t) W
  exact h hinc_bad

end

end Aperanton.SingleShellGoodEventSubGammaRiccati4DForged3
