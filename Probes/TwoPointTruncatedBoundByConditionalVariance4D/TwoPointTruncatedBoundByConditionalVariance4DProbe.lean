/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoPointTruncatedBoundByConditionalVariance4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.TwoPointTruncatedBoundByConditionalVariance4D`

- `K1`: `C2` at `SU2Group` with Wilson's plaquette function, side `32`, radius `2`: the truncated
  two-point function of the cube field at two sites at distance at least `11` is bounded by the
  conditional second moment at the radius `2`. The separation is the only hypothesis.
- `K2`: known answer: `C3` in its two directions chained with `B` the conditional second moment
  at the radius `R` gives `v (R + (R - 1)) ≤ v R`, the monotonicity proved in
  `Aperanton.NestedBallIncrementOrthogonality4D` by another road.
- `K3`: known answer: `C1` then `Y2`: the truncated two-point function is at most the
  single-site variance.
- `K4`: `C3`, first direction, for the cube field at `SU2Group`, side `8`, radius `2`.
-/

set_option autoImplicit false

namespace Aperanton.TwoPointTruncatedBoundByConditionalVariance4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.AnnulusMeanSecondMomentBound4D
open Aperanton.AnnulusMeanSecondMomentAverage4D
open Aperanton.TwoPointTruncatedBoundByConditionalVariance4D

noncomputable section

/-- `K1`: the truncated two-point function of the cube field at `SU2Group`, side `32`, at two
    sites at distance at least `4 * 2 + 3`. -/
theorem probe_k1_two_point_cube_field_su2 (β : ℝ) (x y : Site4D (cube4 32))
    (hsep : 4 * 2 + 3 ≤ torusInfDist 32 x y) :
    |ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 32)
        (fun U ↦
          centred su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 32)
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) x U *
          centred su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 32)
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) y U)| ≤
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 32)
        (fun U ↦ (ballCondExpect SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 32 2 0
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) U -
          fieldMean su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 32)
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) ^ 2) :=
  abs_ymExpect4D_plaqCube_pair_le_condSecondMoment SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (by norm_num) x y hsep

/-- `K2`: the two directions of `C3` chained: the conditional second moment at the radius
    `R + (R - 1)` is at most the one at the radius `R`. -/
theorem probe_k2_condSecondMoment_anti_through_annulus
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M (R + (R - 1)) 0 (ψ 0) U -
          fieldMean s β (cube4 M) ψ) ^ 2) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M R 0 (ψ 0) U - fieldMean s β (cube4 M) ψ) ^ 2) :=
  condSecondMoment_le_of_ymExpect4D_abs_sq_annulusCondCentred_le G hs β hR hψ
    (ymExpect4D_abs_sq_annulusCondCentred_le_of_condSecondMoment_le G hs β hR hψ le_rfl)

/-- `K3`: the truncated two-point function at the separation `4 * R + 3` is at most the
    single-site variance. -/
theorem probe_k3_two_point_le_variance
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R r_loc : ℕ} [NeZero M] (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (x y : Site4D (cube4 M)) (hsep : 4 * R + 3 ≤ torusInfDist M x y)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ z : Site4D (cube4 M), Continuous (ψ z))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    (hψ_loc : ∀ (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ z U₁ = ψ z U₂) :
    |ymExpect4D G s β (cube4 M)
        (fun U ↦ centred s β (cube4 M) ψ x U * centred s β (cube4 M) ψ y U)| ≤
      fieldVar s β (cube4 M) ψ := by
  have h1 := abs_ymExpect4D_centred_pair_le_condSecondMoment G hs β hR hr_le x y hsep ψ
    hψ_cont hψ_shift hψ_loc
  have h2 := ymExpect4D_sq_ballCondExpect_sub_const_le G hs β (R := R) 0 (hψ_cont 0)
    (fieldMean s β (cube4 M) ψ)
  unfold fieldVar
  exact h1.trans h2

/-- `K4`: `C3`, first direction, for the cube field at `SU2Group`, side `8`, radius `2`. -/
theorem probe_k4_order_two_moment_cube_field_su2 (β B : ℝ)
    (hB : ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
      (fun U ↦ (ballCondExpect SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2 0
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) U -
        fieldMean su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) ^ 2) ≤ B) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ |annulusCondCentred SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) 0 U| ^ 2) ≤
      B :=
  ymExpect4D_abs_sq_annulusCondCentred_le_of_condSecondMoment_le SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (by norm_num)
    (continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 0) hB

end

end Aperanton.TwoPointTruncatedBoundByConditionalVariance4DProbe
