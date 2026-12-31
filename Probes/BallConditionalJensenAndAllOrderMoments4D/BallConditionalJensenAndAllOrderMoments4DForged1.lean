/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BallConditionalJensenAndAllOrderMoments4D

/-!
# Forged control 1: `J2` with the radii in the other order

`ymExpect4D_abs_pow_ballCondExpect_sub_const_anti` asks `r ≤ R`. Here `R ≤ r` is given.
-/
set_option autoImplicit false

namespace Aperanton.BallConditionalJensenAndAllOrderMoments4DForged1

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D

noncomputable section

theorem forged1_moment_anti_with_radii_reversed
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR_bad : R ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ)
    (k : ℕ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ |ballCondExpect G s β M R z Φ U - c| ^ k) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ |ballCondExpect G s β M r z Φ U - c| ^ k) :=
  ymExpect4D_abs_pow_ballCondExpect_sub_const_anti G hs β (r := r) (R := R) hrR_bad z hΦ c k

end

end Aperanton.BallConditionalJensenAndAllOrderMoments4DForged1
