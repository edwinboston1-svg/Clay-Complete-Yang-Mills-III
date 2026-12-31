/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

/-!
# Forged Probe 2: Truncated Collar `R_b + r₀` vs `R_b + 2 * r₀ + 4` on `dressedBallCondExpect`
# (`LEAN_RC=1`)

Hands exterior agreement `hW_bad` only on `torusInfDist M z_box e.1 ≤ R_b + r₀` where
`R_b + 2 * r₀ + 4` is required on the coarse lattice ball conditional measure in
`dressedBallCondExpect_congr_collar` (`USCC3a.2`; must fail with a type mismatch).
-/

set_option autoImplicit false

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

theorem forged2_truncated_collar_dressedBallCondExpect
    (G : Type*) [i1 : Group G] [i2 : TopologicalSpace G] [i3 : IsTopologicalGroup G]
    [i4 : CompactSpace G] [i5 : T2Space G] [i6 : SecondCountableTopology G]
    [i7 : MeasurableSpace G] [i8 : BorelSpace G]
    (s : G → ℝ) (β_eff c_rect : ℝ)
    {M R_b r₀ : ℕ} [iM : NeZero M] (z_box : Site4D (cube4 M))
    (Φ_loc : (PatchLinkIdx r₀ → G) → ℝ)
    {Ψ : (Link4D (cube4 M) → G) → ℝ}
    (hΨ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), torusInfDist M z_box e.1 ≤ R_b → U₁ e = U₂ e) → Ψ U₁ = Ψ U₂)
    {W₁ W₂ : Link4D (cube4 M) → G}
    (hW_bad : ∀ e : Link4D (cube4 M),
      torusInfDist M z_box e.1 ≤ R_b + r₀ → W₁ e = W₂ e) :
    dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ W₁ =
      dressedBallCondExpect G s β_eff c_rect M R_b z_box Φ_loc Ψ W₂ :=
  @dressedBallCondExpect_congr_collar G i1 i2 i3 i4 i5 i6 i7 i8 s β_eff c_rect
    M R_b r₀ iM z_box Φ_loc Ψ hΨ_loc W₁ W₂ hW_bad
