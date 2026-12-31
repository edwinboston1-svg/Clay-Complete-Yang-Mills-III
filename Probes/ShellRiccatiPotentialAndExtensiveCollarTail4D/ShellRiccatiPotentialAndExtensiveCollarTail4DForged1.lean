/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

/-!
# Forged control 1: `EB2` with `r ≤ M` instead of `8 * r + 8 ≤ M`

`evenCollarBandGoodEvent4D_compl_prob_le_evenBox` asks `8 * r + 8 ≤ M` so that the `r ^ 4`
even-site plaquettes of `evenBandPlaqSet M r` neither collide modulo `M` nor wrap back into
`ballLinkPred M (2 * r) 0`. Countermodel at `M = 4`, `n = 2`, `r = 4` (`r ≤ M` holds): modulo `4`,
`evenBandSite 4 4` takes only `2 ^ 4 = 16` distinct sites rather than `4 ^ 4 = 256`, so the true
event tests `16` plaquettes rather than `256`.
-/
set_option autoImplicit false

namespace Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

noncomputable section

theorem forged1_band_prob_without_torus_margin
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {M n r : ℕ} [NeZero M] (hMn : M = 2 * n) (hM_bad : r ≤ M)
    {β δ_band : ℝ} (hβ : 1 ≤ β) :
    ymExpect4D G F.wilsonPlaq β (cube4 M)
        ((evenCollarBandGoodEvent4D F δ_band M r)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      ((evenCollarBandGoodEvent4D_compl_prob_le_evenBox F).choose *
        β ^ (8 * Module.finrank ℝ F.lieAlg) *
        Real.exp (-(β * δ_band))) ^ (r ^ 4) := by
  have h := (evenCollarBandGoodEvent4D_compl_prob_le_evenBox F).choose_spec.2
    (M := M) (n := n) (r := r) hMn
  exact h hM_bad hβ

end

end Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4DForged1
