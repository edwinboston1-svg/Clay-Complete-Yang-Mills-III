/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanSecondMomentBound4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.AnnulusMeanSecondMomentBound4D`

- `K1`: `Y4` at `SU2Group` with Wilson's plaquette function, side `8`, radius `2`, for the
  field of the moment hypothesis, `plaqCubeCellField`: its continuity at the origin is proved,
  so the statement has no hypothesis.
- `K2`: known answer: `Y1` with `Φ` a constant function equal to `c`: every term is the
  expectation of the square of a difference, and the identity holds.
- `K3`: `Y2` then `Y3` chained at a general centre.
- `K4`: `Y4` for a general field with `ψ 0` continuous.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMeanSecondMomentBound4DProbe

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

noncomputable section

/-- `K1`: for the cube field of the moment hypothesis at `SU2Group`, side `8`, radius `2`: the
    second moment of the annulus mean is at most the single-site variance. No hypothesis. -/
theorem probe_k1_cube_field_su2 (β : ℝ) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ annulusCondCentred SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) 0 U ^ 2) ≤
      fieldVar su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  ymExpect4D_sq_annulusCondCentred_le_fieldVar SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (by norm_num)
    (continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 0)

/-- `K2`: `Y1` for a constant function. -/
theorem probe_k2_total_variance_constant
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) (c : ℝ) :
    ymExpect4D G s β (cube4 M) (fun _ ↦ (c - c) ^ 2) =
      ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M R z (fun _ ↦ c) U - c) ^ 2) +
        ymExpect4D G s β (cube4 M)
          (fun U ↦ (c - ballCondExpect G s β M R z (fun _ ↦ c) U) ^ 2) :=
  ymExpect4D_sq_sub_const_eq_ballCondExpect_split G hs β (R := R) z
    (Φ := fun _ ↦ c) continuous_const c

/-- `K3`: `Y3` then `Y2` at a general centre. -/
theorem probe_k3_chain_general_centre
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ z U ^ 2) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ (ψ z U - fieldMean s β (cube4 M) ψ) ^ 2) :=
  (ymExpect4D_sq_annulusCondCentred_le G hs β hR z hψ).trans
    (ymExpect4D_sq_ballCondExpect_sub_const_le G hs β (R := R) z hψ
      (fieldMean s β (cube4 M) ψ))

/-- `K4`: `Y4` for a general field. -/
theorem probe_k4_general_field
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0)) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ 0 U ^ 2) ≤
      fieldVar s β (cube4 M) ψ :=
  ymExpect4D_sq_annulusCondCentred_le_fieldVar G hs β hR hψ

end

end Aperanton.AnnulusMeanSecondMomentBound4DProbe
