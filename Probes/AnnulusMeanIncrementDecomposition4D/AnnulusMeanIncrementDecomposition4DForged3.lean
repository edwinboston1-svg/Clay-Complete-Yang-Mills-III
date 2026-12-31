/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanIncrementDecomposition4D

/-!
# Forged control 3: `Z1` at a radius that may be zero

`annulusCondCentred_eq_outer_add_weighted_increments` asks `1 ≤ R`. Here only `0 ≤ R`: at
`R = 0` the annulus mean is `0` and the outer term is not.
-/
set_option autoImplicit false

namespace Aperanton.AnnulusMeanIncrementDecomposition4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D
open Aperanton.AnnulusMeanIncrementDecomposition4D

noncomputable section

theorem forged3_decomposition_at_radius_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M R : ℕ} [NeZero M] (hR_bad : 0 ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) :
    annulusCondCentred G s β M R ψ z W =
      (ballCondExpect G s β M (R + R) z (ψ z) W - fieldMean s β (cube4 M) ψ) +
        ∑ i : Fin R, (((i : ℕ) : ℝ) + 1) / (R : ℝ) *
          (ballCondExpect G s β M (R + i) z (ψ z) W -
            ballCondExpect G s β M (R + (i + 1)) z (ψ z) W) :=
  annulusCondCentred_eq_outer_add_weighted_increments G s β (R := R) hR_bad ψ z W

end

end Aperanton.AnnulusMeanIncrementDecomposition4DForged3
