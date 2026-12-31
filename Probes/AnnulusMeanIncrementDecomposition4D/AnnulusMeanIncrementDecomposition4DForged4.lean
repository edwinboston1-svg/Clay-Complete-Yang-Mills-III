/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanIncrementDecomposition4D

/-!
# Forged control 4: `Z2` at a radius that may be zero

`ymExpect4D_sq_annulusCondCentred` asks `1 ≤ R`. Here only `0 ≤ R`.
-/
set_option autoImplicit false

namespace Aperanton.AnnulusMeanIncrementDecomposition4DForged4

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D
open Aperanton.AnnulusMeanIncrementDecomposition4D

noncomputable section

theorem forged4_second_moment_at_radius_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR_bad : 0 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ z U ^ 2) =
      ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M (R + R) z (ψ z) U -
            fieldMean s β (cube4 M) ψ) ^ 2) +
        ∑ i : Fin R, ((((i : ℕ) : ℝ) + 1) / (R : ℝ)) ^ 2 *
          ymExpect4D G s β (cube4 M)
            (fun U ↦ (ballCondExpect G s β M (R + i) z (ψ z) U -
              ballCondExpect G s β M (R + (i + 1)) z (ψ z) U) ^ 2) :=
  ymExpect4D_sq_annulusCondCentred G hs β (R := R) hR_bad z hψ

end

end Aperanton.AnnulusMeanIncrementDecomposition4DForged4
