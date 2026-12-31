/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RadialTwoPointAndStressWard4D

/-!
# Negative Control G1 for `Aperanton.RadialTwoPointAndStressWard4D`

Hands `latticeSchwinger2_tendsto_twoPointRadial` a lattice limit that is off by one: the lattice
two-point functions `latticeSchwinger s (β_lat m) ...` are said to tend to `S 2 F + 1` where the
theorem asks `S 2 F` (must be refused with one `Application type mismatch` at the forged limit).

The first form of this file bent the coupling `β_lat` to another schedule inside
`latticeSchwinger`.  Lean ran out of heartbeats unfolding the two lattice integrals before it
could report the mismatch, and a timeout refuses nothing.  Rewritten 2026-11-21.
-/

set_option autoImplicit false

namespace Aperanton.RadialTwoPointAndStressWard4DForged1

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.RadialTwoPointAndStressWard4D

theorem forged_rw_g1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (hLat_forged : ∀ F : OffDiagSchwartzSubmodule 2,
      Tendsto (fun m : ℕ ↦
        latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 F.1)
        atTop (𝓝 (S 2 F + 1)))
    (F : OffDiagSchwartzSubmodule 2) :
    Tendsto (fun m : ℕ ↦
      latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 F.1)
      atTop
      (𝓝 (∫ x : SpacetimeN 2,
        F.1 x *
          (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 (x 0 - x 1)) : ℂ))) :=
  latticeSchwinger2_tendsto_twoPointRadial s N_lat a_lat β_lat φ_lat
    hC₀ hlaws ho4 hreal hLat_forged F

end Aperanton.RadialTwoPointAndStressWard4DForged1
