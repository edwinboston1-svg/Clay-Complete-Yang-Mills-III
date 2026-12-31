/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BallConditionalJensenAndAllOrderMoments4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.BallConditionalJensenAndAllOrderMoments4D`

- `K1`: `J3` at `SU2Group` with Wilson's plaquette function, side `8`, radius `2`, order `3`, for
  the field of the moment hypothesis, `plaqCubeCellField`: its continuity at the origin is
  proved, so the statement has no hypothesis.
- `K2`: known answer: `J2` at the order `2` is the second-moment statement that
  `Aperanton.AnnulusMeanSecondMomentBound4D` proves by another road (the law of total variance).
- `K3`: known answer: `J1` at the order `1` is the absolute-value inequality of `J0`.
- `K4`: `J4`, second part, used for a general faithful carrier.
-/

set_option autoImplicit false

namespace Aperanton.BallConditionalJensenAndAllOrderMoments4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D

noncomputable section

/-- `K1`: for the cube field of the moment hypothesis at `SU2Group`, side `8`, radius `2`: the
    third absolute moment of the annulus mean is at most the third absolute moment of the
    centred conditional expectation over the ball of radius `2`. No hypothesis. -/
theorem probe_k1_third_moment_cube_field_su2 (β : ℝ) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ |annulusCondCentred SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) 0 U| ^ 3) ≤
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ |ballCondExpect SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2 0
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) U -
          fieldMean su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)| ^ 3) :=
  ymExpect4D_abs_pow_annulusCondCentred_le SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (by norm_num) 0
    (continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 0) 3

/-- `K2`: `J2` at the order `2` gives the second-moment statement. -/
theorem probe_k2_order_two_is_second_moment
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ (Φ U - c) ^ 2) := by
  have h := ymExpect4D_abs_pow_ballCondExpect_sub_const_le G hs β (R := R) z hΦ c 2
  simp only [sq_abs] at h
  exact h

/-- `K3`: `J1` at the order `1` is the absolute-value inequality. -/
theorem probe_k3_order_one_is_abs
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {f : (Link4D (cube4 M) → G) → ℝ} (hf : Continuous f) (W : Link4D (cube4 M) → G) :
    |ballCondExpect G s β M r z f W| ≤ ballCondExpect G s β M r z (fun U ↦ |f U|) W := by
  have h := abs_ballCondExpect_pow_le G hs β (r := r) z hf 1 W
  simp only [pow_one] at h
  exact h

/-- `K4`: the off-diagonal bound of the library, at every order, from the moment bounds of the
    centred conditional expectation of the cube field. -/
theorem probe_k4_hoffB_from_ball_moments
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hκ : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |ballCondExpect G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R 0
                (plaqCubeCellField F.wilsonPlaq 0) U -
              fieldMean F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
                (plaqCubeCellField F.wilsonPlaq)| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ,
      y ∈ ballN 2 ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
      |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
        (twoLoopSpacing ℓ_conf M₀ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
          (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) 2 y| ≤
        (2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))) ^ 2 * (Nat.factorial 2 : ℝ) *
          (1 + δ ^ (-(4 * ((2 : ℕ) : ℤ) + 3))) :=
  (faithful_hoffB_linear_factorial_of_ballCondExpect_moments F hℓ hC_ann huv_pos huv_le1 hK_top
    β_lat hκ).2 2 hδ

end

end Aperanton.BallConditionalJensenAndAllOrderMoments4DProbe
