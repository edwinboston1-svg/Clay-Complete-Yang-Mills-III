/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PathHomotopyUniversalCover4D

/-!
# Forged Control 4 for `Aperanton.PathHomotopyUniversalCover4D`

Drops the homomorphism hypothesis `∀ a b, φ (a * b) = φ a + φ b` in `no_real_hom_on_univProj_ker`,
claiming every function `φ : ker → ℝ` with `φ 1 = 0` vanishes identically (genuinely false on any
non-simply-connected group such as `SO(3)` where `|ker| = 2`; must fail with `rc = 1`).
-/

open Aperanton.ClayYangMillsDefs
open Aperanton.PathHomotopyUniversalCover4D

theorem forged4_drop_homomorphism_hypothesis
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (φ : (univProj L).ker → ℝ) (h1 : φ 1 = 0) :
    ∀ γ : (univProj L).ker, φ γ = 0 :=
  no_real_hom_on_univProj_ker L φ h1 h1
