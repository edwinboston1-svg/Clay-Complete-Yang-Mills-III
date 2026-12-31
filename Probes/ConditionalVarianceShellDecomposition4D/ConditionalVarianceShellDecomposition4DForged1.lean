/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConditionalVarianceShellDecomposition4D

/-!
# Forged control 1: `S1` with the cover given for ANOTHER radius

`ballCondExpect_eq_ymExpect4D_of_cover` asks that every link be in the ball of radius `r`. Here
that is given for a radius `r'`.
-/
set_option autoImplicit false

namespace Aperanton.ConditionalVarianceShellDecomposition4DForged1

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ConditionalVarianceShellDecomposition4D

noncomputable section

theorem forged1_cover_of_another_radius
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r r' : ℕ} [NeZero M] (z : Site4D (cube4 M))
    (hcov_bad : ∀ e : Link4D (cube4 M), ballLinkPred M r' z e)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z Φ W = ymExpect4D G s β (cube4 M) Φ :=
  ballCondExpect_eq_ymExpect4D_of_cover G hs β (r := r) z hcov_bad hΦ W

end

end Aperanton.ConditionalVarianceShellDecomposition4DForged1
