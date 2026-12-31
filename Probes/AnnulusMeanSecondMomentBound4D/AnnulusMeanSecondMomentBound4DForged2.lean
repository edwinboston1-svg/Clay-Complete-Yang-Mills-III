/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanSecondMomentBound4D

/-!
# Forged control 2: `Y4` at a radius that may be zero

`ymExpect4D_sq_annulusCondCentred_le_fieldVar` asks `1 ≤ R`. Here only `0 ≤ R`.
-/
set_option autoImplicit false

namespace Aperanton.AnnulusMeanSecondMomentBound4DForged2

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.AnnulusMeanSecondMomentBound4D

noncomputable section

theorem forged2_fieldVar_bound_at_radius_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR_bad : 0 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0)) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ 0 U ^ 2) ≤
      fieldVar s β (cube4 M) ψ :=
  ymExpect4D_sq_annulusCondCentred_le_fieldVar G hs β (R := R) hR_bad hψ

end

end Aperanton.AnnulusMeanSecondMomentBound4DForged2
