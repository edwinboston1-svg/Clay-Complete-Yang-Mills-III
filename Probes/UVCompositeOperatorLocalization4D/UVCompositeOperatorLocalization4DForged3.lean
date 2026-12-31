/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCompositeOperatorLocalization4D

/-!
# Forged Probe 3: Overlapping Annulus Separation `2 * R ≤ torusInfDist` on `ymExpect4D`
# (`LEAN_RC=1`)

Hands `hsep_bad : ∀ i j, i ≠ j → 2 * R ≤ torusInfDist M (σ i) (σ j)` where `4 * R + 3 ≤ ...` is
required in `ymExpect4D_centred_prod_eq_annulusCondCentred_prod` (overlapping `2 * R` annuli break
Markov factorization on `ymExpect4D`; must fail with a type mismatch at `hsep_bad`).
-/

set_option autoImplicit false

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D

theorem forged3_overlapping_annulus_markov_separation
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R r_loc k : ℕ} [NeZero M] (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (σ : Fin k → Site4D (cube4 M))
    (hsep_bad : ∀ i j : Fin k, i ≠ j → 2 * R ≤ torusInfDist M (σ i) (σ j))
    (ψ : Fin k → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ (i : Fin k) (z : Site4D (cube4 M)), Continuous (ψ i z))
    (hψ_loc : ∀ (i : Fin k) (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ i z U₁ = ψ i z U₂) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, centred s β (cube4 M) (ψ i) (σ i) U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ ∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U) :=
  ymExpect4D_centred_prod_eq_annulusCondCentred_prod G hs β hR hr_le σ hsep_bad ψ hψ_cont hψ_loc
