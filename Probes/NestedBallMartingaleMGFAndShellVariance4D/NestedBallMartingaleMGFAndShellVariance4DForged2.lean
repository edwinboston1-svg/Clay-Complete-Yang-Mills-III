/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D

/-!
# Forged control 2: `MJ2` with reversed radius order (`R ≤ r` instead of `r ≤ R`)

`ymExpect4D_exp_ballCondExpect_sub_const_anti` asks `r ≤ R` (conditioning over a larger ball lowers
exponential moments). Countermodel when reversed (`R = 0 < M = r` at `β = 0`): `κ_M - E Φ = 0` has
exponential moment `1`, whereas a nonconstant local `Φ = κ_0` has `E[exp (t * (Φ - E Φ))] > 1` for
`t ≠ 0`.
-/
set_option autoImplicit false

namespace Aperanton.NestedBallMartingaleMGFAndShellVariance4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D

noncomputable section

theorem forged2_reversed_radius_order
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR_bad : R ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c t : ℝ) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U - c))) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M r z Φ U - c))) :=
  ymExpect4D_exp_ballCondExpect_sub_const_anti G hs β (r := r) (R := R) hrR_bad z hΦ c t

end

end Aperanton.NestedBallMartingaleMGFAndShellVariance4DForged2
