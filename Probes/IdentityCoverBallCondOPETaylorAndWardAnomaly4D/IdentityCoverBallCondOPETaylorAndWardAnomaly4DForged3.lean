/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

/-!
# Forged Control 3 (`BCOW3b` omitting `IsPolyRenormTower4D`): `True` instead of polynomial `Z`

Replaces `hpoly : IsPolyRenormTower4D ... base` in `idc_nonScalar_hB_sub_of_loopSup` by `True`.
Countermodel: on `SU2Group`, setting `base.Z_0mp m = Real.exp ((2 : ℝ) ^ (2 * m))` and evaluating at
`su2DualWitnessConfig` (`plaqDualPseudoscalarField = 1 / 3`) yields
`siteZeroSupNorm (ψ_sc (.pseudoscalar0mp) m) ≥ a_m ^ p_uv * exp(4^m) / 3 > exp(1 / a_m)`.
Must fail with `LEAN_RC=1`, `errors=1`, `warnings=0`, and `0` `?m.` metavariables.

## What this file does not prove
Intentional negative control; proves no theorem.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4DForged3

open Filter Set Topology
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

noncomputable section

theorem forged_nonScalar_subExp_without_polyTower
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf c : ℝ} (hℓ : 0 < ℓ_conf) (hc : 0 < c)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (htriv : True) (α : FullChannelIdx4D) :
    have : ∀ r : ℕ, NeZero (twoLoopTorusSide M₁ K r) := fun r ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K r).ne'⟩
    let base_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base
    ∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv α m) ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) :=
  idc_nonScalar_hB_sub_of_loopSup (G := G) (d_F := d_F) (ℓ_conf := ℓ_conf)
    L F_faith hℓ M₁ β_cross δβ K base p_uv htriv α (c := c) hc

end

end Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4DForged3
