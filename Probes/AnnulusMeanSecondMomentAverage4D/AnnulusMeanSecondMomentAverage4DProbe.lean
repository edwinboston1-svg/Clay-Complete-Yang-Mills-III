/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanSecondMomentAverage4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.AnnulusMeanSecondMomentAverage4D`

- `K1`: `A1` at `SU2Group` with Wilson's plaquette function, side `8`, radius `2`, for the field
  of the moment hypothesis, `plaqCubeCellField`: its continuity at the origin is proved, so the
  statement has no hypothesis.
- `K2`: known answer: at `R = 3` the weights are `1 / 9`, `3 / 9`, `5 / 9`; their sum is one,
  once by the lemma of the module and once by arithmetic.
- `K3`: `A2` then `Y3` chained at a general centre: the second moment at the radius
  `R + (R - 1)` is at most the second moment at the radius `R`.
- `K4`: `A2` at `SU2Group` for `plaqCubeCellField`, side `8`, radius `2`, with no hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMeanSecondMomentAverage4DProbe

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

noncomputable section

/-- `K1`: for the cube field of the moment hypothesis at `SU2Group`, side `8`, radius `2`: the
    second moment of the annulus mean is the average, with the weights `1 / 4` and `3 / 4`, of
    the second moments at the radii `2` and `3`. No hypothesis. -/
theorem probe_k1_average_cube_field_su2 (β : ℝ) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ annulusCondCentred SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) 0 U ^ 2) =
      ∑ i : Fin 2, (2 * ((i : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) ^ 2 *
        ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
          (fun U ↦ (ballCondExpect SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 (2 + i) 0
              (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) U -
            fieldMean su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
              (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) ^ 2) :=
  ymExpect4D_sq_annulusCondCentred_eq_average SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (by norm_num) 0
    (continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 0)

/-- `K2`, by the lemma of the module: the weights at `R = 3` sum to one. -/
theorem probe_k2_weights_three_by_lemma :
    ∑ i : Fin 3, (2 * ((i : ℕ) : ℝ) + 1) / ((3 : ℕ) : ℝ) ^ 2 = 1 :=
  annulusAverageWeights_sum_eq_one (by norm_num)

/-- `K2`, by arithmetic: `1 / 9 + 3 / 9 + 5 / 9 = 1`. -/
theorem probe_k2_weights_three_by_arithmetic :
    ∑ i : Fin 3, (2 * ((i : ℕ) : ℝ) + 1) / ((3 : ℕ) : ℝ) ^ 2 = 1 := by
  have h : ∑ i : Fin 3, (2 * ((i : ℕ) : ℝ) + 1) / ((3 : ℕ) : ℝ) ^ 2 =
      ∑ i ∈ Finset.range 3, (2 * (i : ℝ) + 1) / ((3 : ℕ) : ℝ) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (2 * (i : ℝ) + 1) / ((3 : ℕ) : ℝ) ^ 2) 3
  rw [h]
  norm_num [Finset.sum_range_succ]

/-- `K3`: the second moment at the radius `R + (R - 1)` is at most the second moment at the
    radius `R`, through the annulus mean. -/
theorem probe_k3_sandwich_general_centre
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M (R + (R - 1)) z (ψ z) U -
          fieldMean s β (cube4 M) ψ) ^ 2) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ) ^ 2) :=
  (ymExpect4D_sq_annulusCondCentred_ge G hs β hR z hψ).trans
    (ymExpect4D_sq_annulusCondCentred_le G hs β hR z hψ)

/-- `K4`: the lower bound for the cube field of the moment hypothesis at `SU2Group`, side `8`,
    radius `2`. No hypothesis. -/
theorem probe_k4_lower_bound_cube_field_su2 (β : ℝ) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ (ballCondExpect SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 (2 + (2 - 1)) 0
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) U -
          fieldMean su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) ^ 2) ≤
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ annulusCondCentred SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) 0 U ^ 2) :=
  ymExpect4D_sq_annulusCondCentred_ge SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (by norm_num) 0
    (continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 0)

end

end Aperanton.AnnulusMeanSecondMomentAverage4DProbe
