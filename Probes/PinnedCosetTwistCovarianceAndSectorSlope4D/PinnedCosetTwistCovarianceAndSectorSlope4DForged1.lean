/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

/-!
# Forged Control 1: `pinnedLinkAct` Invariance Dropped in `ymCov4D_twRatio_eq_pinnedCosetTwistRatio`

Countermodel: for `S = ∅` and `C = Subgroup.center SU2Group`, a center-odd Polyakov loop `F` is
inverted by odd `C`-link flips, so `ymCov4D (pinnedCosetTwistRatio ...) F = 0` when `ζ` is center-
even while `ymCov4D (twRatio ...) F` need not match for center-sensitive observables.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

example (C : Subgroup SU2Group) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S : Finset (Link4D N)) {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    (ζ : Plaquette4D N → SU2Group) {F : (Link4D N → SU2Group) → ℝ} (hF_cont : Continuous F)
    (hF_bad : ∀ U : Link4D N → SU2Group, F U = F U) :
    ymCov4D SU2Group s β N (twRatio s β ζ) F =
      ymCov4D SU2Group s β N (pinnedCosetTwistRatio SU2Group C S s β ζ) F :=
  ymCov4D_twRatio_eq_pinnedCosetTwistRatio SU2Group C (N := N) S (s := s) hs β ζ
    (F := F) hF_cont hF_bad
