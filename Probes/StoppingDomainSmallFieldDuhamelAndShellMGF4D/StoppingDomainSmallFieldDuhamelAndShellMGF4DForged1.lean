/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D

/-!
# Forged Control 1 for `Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D`

Bends `0 < β` to `β < 0` in `domCondExpect_sub_coldWall_le_sum_bdryCov` (while binding
`ymExpect4D`). Falsified at `β = -1 < 0`, where `β * ∑_{p ∈ domBdryPlaqs M D} sSup |...| ≤ 0`
cannot bound a strictly positive conditional shift `|domCondExpect ... W - domCondExpect ... 1|`.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D

namespace Aperanton.Probes.StoppingDomainSmallFieldDuhamelAndShellMGF4D

/-- **Forged1:** claims `domCondExpect_sub_coldWall_le_sum_bdryCov` under negative coupling
    `β < 0` (`ymExpect4D` bound context). Must be rejected by the kernel. -/
theorem forged1_coldWall_negative_beta
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ_neg : β < 0)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G)
    (_hym : ymExpect4D G s β (cube4 M) (fun _ ↦ (1 : ℝ)) = 1)
    (hΦ_int : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      Φ (patchDomLinks M D u_in W) = Φ (patchDomLinks M D u_in 1)) :
    |domCondExpect G s β M D Φ W - domCondExpect G s β M D Φ 1| ≤
      β * ∑ p ∈ domBdryPlaqs M D,
        sSup ((fun t : ℝ ↦ |duhamelDomCov G s β M D 1 W t Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
            s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|) '' Set.Icc 0 1) :=
  @domCondExpect_sub_coldWall_le_sum_bdryCov G
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    s hs β hβ_neg M inferInstance D Φ hΦ W hΦ_int

end Aperanton.Probes.StoppingDomainSmallFieldDuhamelAndShellMGF4D
