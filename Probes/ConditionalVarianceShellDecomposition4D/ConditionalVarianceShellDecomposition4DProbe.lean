/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConditionalVarianceShellDecomposition4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.ConditionalVarianceShellDecomposition4D`

- `K1`: `S4` at `SU2Group` with Wilson's plaquette function, side `8`, radius `2`, with `4`
  shells beyond the annulus (`8 ≤ 2 + 2 + 4`), for the field of the moment hypothesis,
  `plaqCubeCellField`: no hypothesis.
- `K2`: known answer: at a radius of at least the side, the second moment about the mean of the
  conditional expectation is `0` (`S3` with no shell).
- `K3`: known answer: `S2` with one shell is the statement that
  `Aperanton.NestedBallIncrementOrthogonality4D` proves for two radii.
- `K4`: `S1` at `SU2Group`, side `8`, radius `8`.
-/

set_option autoImplicit false

namespace Aperanton.ConditionalVarianceShellDecomposition4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ConditionalVarianceShellDecomposition4D

noncomputable section

/-- `K1`: the second moment of the annulus mean of the cube field at `SU2Group`, side `8`,
    radius `2`, as a weighted sum over six shells. No hypothesis. -/
theorem probe_k1_weighted_shells_cube_field_su2 (β : ℝ) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ annulusCondCentred SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) 0 U ^ 2) =
      ∑ i : Fin 2, ((((i : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) ^ 2 *
          ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
            (fun U ↦ (ballCondExpect SU2Group
                su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 (2 + i) 0
                (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) U -
              ballCondExpect SU2Group
                su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 (2 + (i + 1)) 0
                (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0)
                U) ^ 2) +
        ∑ i ∈ Finset.range 4,
          ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
            (fun U ↦ (ballCondExpect SU2Group
                su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 (2 + 2 + i) 0
                (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) U -
              ballCondExpect SU2Group
                su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 (2 + 2 + (i + 1)) 0
                (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0)
                U) ^ 2) :=
  ymExpect4D_sq_annulusCondCentred_eq_weighted_shells SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (by norm_num)
    (continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 0) 4 (by norm_num)

/-- `K2`: at a radius of at least the side the second moment about the mean is `0`. -/
theorem probe_k2_second_moment_zero_at_cover
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hMR : M ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M R z Φ U - ymExpect4D G s β (cube4 M) Φ) ^ 2) = 0 := by
  have h := ymExpect4D_sq_ballCondExpect_sub_mean_eq_sum_increments G hs β z hΦ R 0
    (by omega)
  rw [Finset.sum_range_zero] at h
  exact h

/-- `K3`: `S2` with one shell. -/
theorem probe_k3_one_shell
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) (R : ℕ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) =
      ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M (R + 1) z Φ U - c) ^ 2) +
        ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M (R + 0) z Φ U -
            ballCondExpect G s β M (R + (0 + 1)) z Φ U) ^ 2) := by
  have h := ymExpect4D_sq_ballCondExpect_sub_const_eq_sum_increments G hs β z hΦ c R 1
  rw [Finset.sum_range_one] at h
  exact h

/-- `K4`: on the torus of side `8` the conditional expectation over the ball of radius `8` is
    the Wilson expectation. -/
theorem probe_k4_cover_su2 (β : ℝ) {Φ : (Link4D (cube4 8) → SU2Group) → ℝ}
    (hΦ : Continuous Φ) (W : Link4D (cube4 8) → SU2Group) :
    ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 8 0 Φ W =
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8) Φ :=
  ballCondExpect_eq_ymExpect4D_of_side_le SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (le_refl 8) 0 hΦ W

end

end Aperanton.ConditionalVarianceShellDecomposition4DProbe
