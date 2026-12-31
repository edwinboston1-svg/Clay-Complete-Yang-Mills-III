/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D

/-!
# Forged control 1: `W1_ind` with an interior event (`ballLinkPred`) instead of an exterior event

`ymExpect4D_indicator_mul_ballCondExpect_eq` asks `E_ext` to depend only on exterior links
`¬ ballLinkPred M r z e` so that `E_ext.indicator` commutes with `ballCondExpect r z`. Countermodel
when `E_ext` depends on `ballLinkPred M r z e`: on `G = SU2Group` at `β = 0`, `M = 4`, `r = 1`,
`G_ext _ = 1`, and `Φ U = charPlaq SU2Group su2FundRep (U (0, 0))` (Haar mean `0`, so
`ballCondExpect 1 0 Φ = 0`), taking `E_in = {U | 0 < Φ U}` gives RHS `= 0` while LHS `> 0`.
-/
set_option autoImplicit false

namespace Aperanton.NestedBallMartingaleMGFAndShellVariance4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D

noncomputable section

theorem forged1_interior_event_markov_tower
    (G : Type) [instG : Group G] [instTop : TopologicalSpace G]
    [instTG : IsTopologicalGroup G] [instComp : CompactSpace G]
    [instT2 : T2Space G] [instSC : SecondCountableTopology G]
    [instMeas : MeasurableSpace G] [instBor : BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [instNe : NeZero M]
    (z : Site4D (cube4 M))
    {E_in : Set (Link4D (cube4 M) → G)} (hE_meas : MeasurableSet E_in)
    (hE_bad : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M r z e → U₁ e = U₂ e) →
        (U₁ ∈ E_in ↔ U₂ ∈ E_in))
    {G_ext Φ : (Link4D (cube4 M) → G) → ℝ}
    (hG : Continuous G_ext) (hΦ : Continuous Φ)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r z e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ E_in.indicator G_ext U * Φ U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ E_in.indicator G_ext U * ballCondExpect G s β M r z Φ U) :=
  @ymExpect4D_indicator_mul_ballCondExpect_eq.{0} G instG instTop instTG instComp instT2 instSC
    instMeas instBor s hs β M r instNe z E_in hE_meas hE_bad G_ext Φ hG hΦ hG_ext

end

end Aperanton.NestedBallMartingaleMGFAndShellVariance4DForged1
