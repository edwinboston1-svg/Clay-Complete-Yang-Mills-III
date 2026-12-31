/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedFibreAndCoarseCumulant4D

/-!
# Forged Probe 1: Insufficient Coarse Separation `R i + R j + 1` on `iterCondExpect` (`LEAN_RC=1`)

Hands `hsep_bad : ∀ i j, i ≠ j → R i + R j + 1 ≤ torusInfDist M (z i) (z j)` where
`R i + R j + 3 ≤ torusInfDist M (z i) (z j)` is required on the lattice measure in
`iterCondExpect_disjoint_pyramids_prod_eq` (must fail with a type mismatch at `hsep_bad`).
-/

set_option autoImplicit false

open BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D

theorem forged1_insufficient_pyramid_separation
    (G : Type*) [i1 : Group G] [i2 : TopologicalSpace G] [i3 : IsTopologicalGroup G]
    [i4 : CompactSpace G] [i5 : T2Space G] [i6 : SecondCountableTopology G]
    [i7 : MeasurableSpace G] [i8 : BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r k : ℕ) [iM : NeZero M]
    (z : Fin k → Site4D (cube4 M)) (R : Fin k → ℕ)
    (hsep_bad : ∀ i j : Fin k, i ≠ j → R i + R j + 1 ≤ torusInfDist M (z i) (z j))
    (F : Fin k → (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (hF_cont : ∀ i : Fin k, Continuous (F i))
    (hF_loc : ∀ (i : Fin k) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M (z i) (coarseProjSite r e.1) ≤ R i → U₁ e = U₂ e) → F i U₁ = F i U₂)
    (V : Link4D (cube4 M) → G) :
    iterCondExpect G s aSeq β₀ (cube4 M) r (fun U ↦ ∏ i : Fin k, F i U) V =
      iterTrajExpect G s aSeq β₀ (cube4 M) r V
        (fun ω ↦ ∏ i : Fin k, pyrCondExpect G s aSeq β₀ M r (R i) (z i) (F i) V ω) :=
  @iterCondExpect_disjoint_pyramids_prod_eq G i1 i2 i3 i4 i5 i6 i7 i8 s hs aSeq β₀ M r k iM
    z R hsep_bad F hF_cont hF_loc V
