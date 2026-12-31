/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallIncrementOrthogonality4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.NestedBallIncrementOrthogonality4D`

- `K1`: `X2` at `SU2Group` with Wilson's plaquette function, side `8`: the increments over the
  consecutive radius ranges `[1, 2]` and `[2, 3]` are orthogonal.
- `K2`: known answer: `X3` at `r = R` forces the second moment of the null increment to be `0`.
- `K3`: `X4` twice: the second moment about a constant falls along `r ≤ R ≤ R'`.
- `K4`: `X1` with the constant function `1`: an increment has Wilson mean `0`.
-/

set_option autoImplicit false

namespace Aperanton.NestedBallIncrementOrthogonality4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D

noncomputable section

/-- `K1`: consecutive increments at `SU2Group` are orthogonal. -/
theorem probe_k1_consecutive_increments_su2 (β : ℝ)
    {Φ : (Link4D (cube4 8) → SU2Group) → ℝ} (hΦ : Continuous Φ) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
      (fun U ↦
        (ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            β 8 2 0 Φ U -
          ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            β 8 3 0 Φ U) *
        (ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            β 8 1 0 Φ U -
          ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            β 8 2 0 Φ U)) = 0 :=
  ymExpect4D_increment_orthogonal SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β
    (by norm_num) (le_refl 2) (by norm_num) 0 hΦ hΦ

/-- `K2`: at equal radii the identity `X3` forces a null second moment of the increment. -/
theorem probe_k2_null_increment
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M R z Φ U - ballCondExpect G s β M R z Φ U) ^ 2) = 0 := by
  have h := ymExpect4D_sq_ballCondExpect_sub_const G hs β (le_refl R) z hΦ c
  linarith

/-- `K3`: the second moment about a constant falls along `r ≤ R ≤ R'`. -/
theorem probe_k3_second_moment_falls
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R R' : ℕ} [NeZero M]
    (h1 : r ≤ R) (h2 : R ≤ R')
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R' z Φ U - c) ^ 2) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M r z Φ U - c) ^ 2) :=
  (ymExpect4D_sq_ballCondExpect_sub_const_anti G hs β h2 z hΦ c).trans
    (ymExpect4D_sq_ballCondExpect_sub_const_anti G hs β h1 z hΦ c)

/-- `K4`: an increment has Wilson mean `0`. -/
theorem probe_k4_increment_mean_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ (1 : ℝ) *
        (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U)) = 0 :=
  ymExpect4D_mul_increment_eq_zero G hs β hrR z hΦ (G_ext := fun _ ↦ (1 : ℝ))
    continuous_const (fun _ _ _ ↦ rfl)

end

end Aperanton.NestedBallIncrementOrthogonality4DProbe
