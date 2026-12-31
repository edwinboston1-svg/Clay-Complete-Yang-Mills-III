/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

/-!
# Forged Control 3: Sup Bound `|F U| ≤ B_F` Bent to `|F U| ≤ B_F + 1` in `PCTC3c`

Countermodel: at `B_F = 0`, `|F U| ≤ 1` allows a plaquette observable `F` with non-zero covariance
against `twRatio` at `β = 1` on `SU2Group`, whereas `4 * 0 * (η + E[1 - χ]) = 0`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

example (C : Subgroup SU2Group) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (S : Finset (Link4D N)) {s : SU2Group → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : SU2Group, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : SU2Group, s u⁻¹ = s u)
    (β : ℝ) (z : Fin 4 → SU2Group) (hz : ∀ ν, z ν ∈ Subgroup.center SU2Group)
    {F : (Link4D N → SU2Group) → ℝ} (hF_cont : Continuous F)
    {B_F : ℝ} (hBF_nn : 0 ≤ B_F) (hF_bad : ∀ U, |F U| ≤ B_F + 1)
    (hF_inv : ∀ (m : {e : Link4D N // e ∉ S} → C) (U : Link4D N → SU2Group),
      F (pinnedLinkAct SU2Group S m U) = F U)
    {χ : (Link4D N → SU2Group) → ℝ} (hχ_cont : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (h_lo : ∀ U,
      χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio SU2Group C S s β (timeTwist 0 z) U) :
    |ymCov4D SU2Group s β N (twRatio s β (timeTwist 0 z)) F| ≤
      4 * B_F * (η + ymExpect4D SU2Group s β N (fun U ↦ 1 - χ U)) :=
  abs_ymCov4D_twRatio_le_of_oneSided_pinned SU2Group C (N := N) (n := n) hN0 hn S
    (s := s) hs hs_conj hs_inv β z hz (F := F) hF_cont (B_F := B_F) hBF_nn hF_bad hF_inv
    (χ := χ) hχ_cont hχ0 hχ1 (η := η) hη h_lo
