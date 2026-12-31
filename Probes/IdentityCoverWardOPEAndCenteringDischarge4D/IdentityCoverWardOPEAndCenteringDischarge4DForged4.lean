/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

/-!
# Forged Control 4 (`WC4a` exterior-ball bend): `ballLinkPred M R` instead of `ballLinkPred M (2*R)`

Bends `hH_ext` in `ymExpect4D_ext_mul_centred_prod_eq_annulusCondCentred_prod` from outer annulus
radius `2 * R` down to inner radius `R`.
Countermodel: at `k = 1`, `R = 2`, `β > 0`, an observable `H_ext` supported on a shell plaquette at
distance `R + 1 = 3` from `σ 0` is exterior to `ballLinkPred M R (σ 0)` (`3 > 2`), yet lies INSIDE
the outer radius `R + 1 < 2 * R = 4` integrated out by `annulusCondCentred`, so conditioning `ψ 0`
on `ballLinkPred M (R + 1) (σ 0)` without holding `H_ext` exterior alters `ymExpect4D`.
Must fail with `LEAN_RC=1`, `errors=1`, `warnings=0`, and `0` `?m.` metavariables.

## What this file does not prove
Intentional negative control; proves no theorem.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverWardOPEAndCenteringDischarge4DForged4

open Finset
open Aperanton.ClayMillenniumSpec4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

noncomputable section

theorem forged_exterior_only_outside_inner_radius
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R r_loc k : ℕ} [NeZero M] (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (σ : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 3 ≤ torusInfDist M (σ i) (σ j))
    (H_ext : (Link4D (cube4 M) → G) → ℝ) (hH_cont : Continuous H_ext)
    (hH_ext_inner : ∀ (i : Fin k) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R (σ i) e → U₁ e = U₂ e) →
      H_ext U₁ = H_ext U₂)
    (ψ : Fin k → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ (i : Fin k) (z : Site4D (cube4 M)), Continuous (ψ i z))
    (hψ_loc : ∀ (i : Fin k) (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ i z U₁ = ψ i z U₂) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ H_ext U * ∏ i : Fin k, centred s β (cube4 M) (ψ i) (σ i) U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ H_ext U * ∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U) :=
  ymExpect4D_ext_mul_centred_prod_eq_annulusCondCentred_prod G (s := s) hs β
    (M := M) (R := R) (r_loc := r_loc) (k := k) hR hr_le σ hsep H_ext hH_cont
    hH_ext_inner ψ hψ_cont hψ_loc

end

end Aperanton.IdentityCoverWardOPEAndCenteringDischarge4DForged4
