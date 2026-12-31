/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanSecondMomentAverage4D

/-!
# Forged control 3: `A1` with the continuity of the field at ANOTHER site

`ymExpect4D_sq_annulusCondCentred_eq_average` asks the continuity of `ψ z` at the centre `z`.
Here the continuity is given at another site `z'`.
-/
set_option autoImplicit false

namespace Aperanton.AnnulusMeanSecondMomentAverage4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.AnnulusMeanSecondMomentAverage4D

noncomputable section

theorem forged3_average_with_continuity_at_another_site
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z z' : Site4D (cube4 M))
    (hψ_bad : Continuous (ψ z')) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ z U ^ 2) =
      ∑ i : Fin R, (2 * ((i : ℕ) : ℝ) + 1) / (R : ℝ) ^ 2 *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M (R + i) z (ψ z) U -
            fieldMean s β (cube4 M) ψ) ^ 2) :=
  ymExpect4D_sq_annulusCondCentred_eq_average G hs β hR (ψ := ψ) z hψ_bad

end

end Aperanton.AnnulusMeanSecondMomentAverage4DForged3
