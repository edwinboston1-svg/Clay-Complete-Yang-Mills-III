/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

/-!
# Forged Probe 3: Overlapping Separation `R` vs `2 * R + 3` on `fineSourceGenZ` (`LEAN_RC=1`)

Hands `hsep_bad` with `R ≤ torusInfDist M (z i) (z j)` where `2 * R + 3 ≤ torusInfDist M (z i)
(z j)` is required on the lattice trajectory Gibbs measure in
`fineSourceGenZ_eq_jointTraj_pyrSourceCGF` (`USCC1a.1`; must fail with a type mismatch).
-/

set_option autoImplicit false

open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

theorem forged3_overlapping_pyramid_source_cgf
    (G : Type*) [i1 : Group G] [i2 : TopologicalSpace G] [i3 : IsTopologicalGroup G]
    [i4 : CompactSpace G] [i5 : T2Space G] [i6 : SecondCountableTopology G]
    [i7 : MeasurableSpace G] [i8 : BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R : ℕ} [iM : NeZero M] (z : Fin 4 → Site4D (cube4 M))
    (hsep_bad : ∀ i j : Fin 4, i ≠ j → R ≤ torusInfDist M (z i) (z j))
    (F : Fin 4 → (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (hF_cont : ∀ i : Fin 4, Continuous (F i))
    (hF_loc : ∀ (i : Fin 4) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M (z i) (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → F i U₁ = F i U₂)
    (t : Fin 4 → ℝ) :
    fineSourceGenZ G s β₀ M r F t =
      jointTrajExpect G s aSeq β₀ (cube4 M) r
        (fun p ↦ Real.exp (∑ i : Fin 4,
          pyrSourceCGF G s aSeq β₀ M r R (z i) (F i) (t i) p.1 p.2)) :=
  @fineSourceGenZ_eq_jointTraj_pyrSourceCGF G i1 i2 i3 i4 i5 i6 i7 i8 s hs aSeq β₀
    M r R iM z hsep_bad F hF_cont hF_loc t
