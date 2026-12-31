/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoPointTruncatedBoundByConditionalVariance4D

/-!
# Forged control 3: `C3` with the bound of the conditional second moment at ANOTHER radius

`ymExpect4D_abs_sq_annulusCondCentred_le_of_condSecondMoment_le` asks the bound of the
conditional second moment at the radius `R` of the annulus mean. Here it is given at a radius
`R'`.
-/
set_option autoImplicit false

namespace Aperanton.TwoPointTruncatedBoundByConditionalVariance4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.TwoPointTruncatedBoundByConditionalVariance4D

noncomputable section

theorem forged3_order_two_moment_from_another_radius
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R R' : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0)) {B : ℝ}
    (hB_bad : ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M R' 0 (ψ 0) U - fieldMean s β (cube4 M) ψ) ^ 2) ≤ B) :
    ymExpect4D G s β (cube4 M) (fun U ↦ |annulusCondCentred G s β M R ψ 0 U| ^ 2) ≤ B :=
  ymExpect4D_abs_sq_annulusCondCentred_le_of_condSecondMoment_le G hs β hR hψ hB_bad

end

end Aperanton.TwoPointTruncatedBoundByConditionalVariance4DForged3
