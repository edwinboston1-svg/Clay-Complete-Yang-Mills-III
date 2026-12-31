/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

/-!
# Forged Control 2 (`BCOW2b` lattice-spacing separation bend): `0 ≤ δ` instead of `2*(r+2)*a ≤ δ`

Bends `ha_small : ((2 * (r_sd + r_chan + 2) : ℕ) : ℝ) * a ≤ δ` in
`spectatorLinkContactOp_eq_zero_of_offDiag_sep` to `0 ≤ δ`.
Countermodel: at `a = 1`, `δ = 1 / 2`, `x 0 = 0`, `x 1 = ![3 / 4, 0, 0, 0]` (`‖x 0 - x 1‖ = 3 / 4
≥ δ`), both continuum points floor to the same lattice cell `0`, so varying a link of
`plaqCubeCellField` at `0` alters the spectator `plaqCubeCellField` at `0` (`contact ≠ 0`).
Must fail with `LEAN_RC=1`, `errors=1`, `warnings=0`, and `0` `?m.` metavariables.

## What this file does not prove
Intentional negative control; proves no theorem.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4DForged2

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

noncomputable section

theorem forged_contact_zero_without_spacing_sep
    {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ)
    {M r_sd r_chan r_ord : ℕ} [NeZero M] {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (ha_weak : 0 ≤ δ)
    (hbox : 2 * δ ≤ (M : ℝ) * a)
    (i₀ : Fin (r_ord + 2))
    (Φ : Fin (r_ord + 2) → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hΦ_loc : ∀ (j : Fin (r_ord + 2)) (z : Site4D (cube4 M))
      (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_chan z e.1 → U₁ e = U₂ e) →
      Φ j z U₁ = Φ j z U₂)
    {ι : Type*} [Fintype ι]
    (e_at : ι → Site4D (cube4 M) → Link4D (cube4 M))
    (he_near : ∀ (α : ι) (x : Site4D (cube4 M)), SiteNear4D (cube4 M) r_sd x (e_at α x).1)
    (g_step : ι → G)
    (K_pre : ι → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    {y : SpacetimeN (r_ord + 2)}
    (hy_sh : y ∈ offDiagShell4D (r_ord + 2) δ)
    (hy_bl : y ∈ ballN (r_ord + 2) ((M : ℝ) * a / 4))
    (U : Link4D (cube4 M) → G) :
    spectatorLinkContactOp s β i₀ Φ e_at g_step K_pre
      (fun j ↦ idxSite (cube4 M) (cellIdx a (r_ord + 2) y j)) U = 0 :=
  spectatorLinkContactOp_eq_zero_of_offDiag_sep (G := G) (M := M) (r_sd := r_sd)
    (r_chan := r_chan) (r_ord := r_ord) (a := a) (δ := δ) (ι := ι) (y := y)
    s β ha hδ ha_weak hbox i₀ Φ hΦ_loc e_at he_near g_step K_pre hy_sh hy_bl U

end

end Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4DForged2
