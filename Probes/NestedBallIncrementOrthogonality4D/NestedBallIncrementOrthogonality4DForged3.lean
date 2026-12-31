/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallIncrementOrthogonality4D

/-!
# Forged control 3: `X3` with the radii in the wrong order

`ymExpect4D_sq_ballCondExpect_sub_const` asks `r ≤ R`. Here `R ≤ r`.
-/
set_option autoImplicit false

namespace Aperanton.NestedBallIncrementOrthogonality4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D

noncomputable section

theorem forged3_second_moment_split_with_the_radii_reversed
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR_bad : R ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M r z Φ U - c) ^ 2) =
      ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) +
        ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U) ^ 2) :=
  ymExpect4D_sq_ballCondExpect_sub_const G hs β (r := r) (R := R) hrR_bad z hΦ c

end

end Aperanton.NestedBallIncrementOrthogonality4DForged3
