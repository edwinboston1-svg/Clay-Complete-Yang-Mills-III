/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

/-!
# Forged Control 1 (`IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged1`)

`Rule 15.6` bent-`ymExpect4D` hypothesis-weakening control (`§9CN`-clean, unbent conclusion):
weakens translation invariance `φ_0pp k (x + v) (shiftConfig v U) = φ_0pp k x U` to
`φ_0pp k x U = φ_0pp k x U` in `(ymExpect4D_linkMulRight_and_origin_cloverDefect_sd).2`. Must fail
to compile (`LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`); refuted by
`p5a_forged1_countermodel` in `Probe.lean` on `SU2Group` (`β = 1`, `ymExpect4D = 2 ≠ 0`).

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

theorem forged_origin_cloverDefect_without_shift_invariance
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [hN : ∀ k : ℕ, NeZero (N_lat k)]
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_c : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (hφ_bad : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k)))
      (U : Link4D (cube4 (N_lat k)) → G), φ_0pp k x U = φ_0pp k x U)
    (P : CurvatureRenormTower4D) (a β : ℝ) (k : ℕ) (ν : Fin 4)
    (e_at : Fin 1 → Site4D (cube4 (N_lat k)) → Link4D (cube4 (N_lat k)))
    (g_step : Fin 1 → G)
    (K_pre : Fin 1 → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hK_c : ∀ (α : Fin 1) (x : Site4D (cube4 (N_lat k))), Continuous (K_pre α x)) :
    ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
      (latWardCloverDefect C R_aux N_lat φ_0pp P a β k ν e_at g_step K_pre 0) = 0 :=
  ((ymExpect4D_linkMulRight_and_origin_cloverDefect_sd (G := G)).2
    C R_aux N_lat φ_0pp hφ_c hφ_bad P a β k ν e_at g_step K_pre hK_c).1

end Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged1
