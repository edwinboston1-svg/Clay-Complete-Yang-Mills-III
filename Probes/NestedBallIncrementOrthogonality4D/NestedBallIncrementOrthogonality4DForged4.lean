/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallIncrementOrthogonality4D

/-!
# Forged control 4: `X4` with the radii in the wrong order

`ymExpect4D_sq_ballCondExpect_sub_const_anti` asks `r ≤ R`. Here `R ≤ r`: the second moment
would RISE as the ball grows.
-/
set_option autoImplicit false

namespace Aperanton.NestedBallIncrementOrthogonality4DForged4

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D

noncomputable section

theorem forged4_second_moment_rising_with_the_radius
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR_bad : R ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M r z Φ U - c) ^ 2) :=
  ymExpect4D_sq_ballCondExpect_sub_const_anti G hs β (r := r) (R := R) hrR_bad z hΦ c

end

end Aperanton.NestedBallIncrementOrthogonality4DForged4
