/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallConditionalTowerLaw4D

/-!
# Forged control 4: the increment of `W4` with the radii in the wrong order

`ballCondExpect_increment_condMean_zero` asks `r ≤ R`. Here `R ≤ r`.
-/
set_option autoImplicit false

namespace Aperanton.NestedBallConditionalTowerLaw4DForged4

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D

noncomputable section

theorem forged4_increment_with_the_radii_reversed
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR_bad : R ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M R z
      (fun U ↦ ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) W = 0 :=
  ballCondExpect_increment_condMean_zero G hs β (r := r) (R := R) hrR_bad z hΦ W

end

end Aperanton.NestedBallConditionalTowerLaw4DForged4
