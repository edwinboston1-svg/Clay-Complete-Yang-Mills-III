/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BallConditionalJensenAndAllOrderMoments4D

/-!
# Forged control 2: `J3` at a radius that may be zero

`ymExpect4D_abs_pow_annulusCondCentred_le` asks `1 ≤ R`. Here only `0 ≤ R`.
-/
set_option autoImplicit false

namespace Aperanton.BallConditionalJensenAndAllOrderMoments4DForged2

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D

noncomputable section

theorem forged2_annulus_moment_at_radius_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR_bad : 0 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) (k : ℕ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ |annulusCondCentred G s β M R ψ z U| ^ k) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ |ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ| ^ k) :=
  ymExpect4D_abs_pow_annulusCondCentred_le G hs β (R := R) hR_bad z hψ k

end

end Aperanton.BallConditionalJensenAndAllOrderMoments4DForged2
