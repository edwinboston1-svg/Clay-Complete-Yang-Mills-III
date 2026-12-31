/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

/-!
# Forged Control 2: Cutoff Lower Bound `1 - η` Replaced by `0` in `PCTC3b`

Countermodel: on `SU2Group`, `C = ⊥`, `N = cube4 4`, `β = 1`, nontrivial center twist `z`, `χ ≡ 1`,
`η = 0`, `0 ≤ pinnedCosetTwistRatio` holds identically, yet `twRatio` is non-constant so
`ymExpect4D |twRatio - 1| > 0 = 2 * 0 + 2 * 0`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

example (C : Subgroup SU2Group) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (S : Finset (Link4D N)) {s : SU2Group → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : SU2Group, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : SU2Group, s u⁻¹ = s u)
    (β : ℝ) (z : Fin 4 → SU2Group) (hz : ∀ ν, z ν ∈ Subgroup.center SU2Group)
    {χ : (Link4D N → SU2Group) → ℝ} (hχ_cont : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (h_lo_bad : ∀ U, 0 ≤ pinnedCosetTwistRatio SU2Group C S s β (timeTwist 0 z) U) :
    ymExpect4D SU2Group s β N
        (fun U ↦ |pinnedCosetTwistRatio SU2Group C S s β (timeTwist 0 z) U - 1|) ≤
      2 * η + 2 * ymExpect4D SU2Group s β N (fun U ↦ 1 - χ U) :=
  ymExpect4D_abs_pinnedCosetTwistRatio_sub_one_le SU2Group C (N := N) (n := n) hN0 hn S
    (s := s) hs hs_conj hs_inv β z hz (χ := χ) hχ_cont hχ0 hχ1 (η := η) hη h_lo_bad
