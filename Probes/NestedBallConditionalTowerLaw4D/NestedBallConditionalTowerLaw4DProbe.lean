/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallConditionalTowerLaw4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.NestedBallConditionalTowerLaw4D`

- `K1`: `W3` at `SU2Group` with Wilson's plaquette function, on the torus of side `8`, radii
  `1 ≤ 2`.
- `K2`: known answer: with `r = R` the tower law is idempotence of the conditional expectation.
- `K3`: the reverse-martingale form along the radii `R + j`: the step `W3` and the increment
  `W4` at consecutive radii.
- `K4`: `W5` at `SU2Group`, `W1` for a constant function of the exterior, and `W2`.
-/

set_option autoImplicit false

namespace Aperanton.NestedBallConditionalTowerLaw4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D

noncomputable section

/-- `K1`: the tower law at `SU2Group`, side `8`, radii `1 ≤ 2`. -/
theorem probe_k1_tower_su2 (β : ℝ) {Φ : (Link4D (cube4 8) → SU2Group) → ℝ}
    (hΦ : Continuous Φ) (W : Link4D (cube4 8) → SU2Group) :
    ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2 0
        (ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β 8 1 0 Φ) W =
      ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2 0
        Φ W :=
  ballCondExpect_tower SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (by norm_num) 0 hΦ W

/-- `K2`: idempotence. -/
theorem probe_k2_idempotent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M R z (ballCondExpect G s β M R z Φ) W =
      ballCondExpect G s β M R z Φ W :=
  ballCondExpect_tower G hs β (le_refl R) z hΦ W

/-- `K3`: one step of the reverse martingale along the radii `R + j`, and its increment. -/
theorem probe_k3_reverse_martingale_step
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (R j : ℕ)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M (R + (j + 1)) z (ballCondExpect G s β M (R + j) z Φ) W =
        ballCondExpect G s β M (R + (j + 1)) z Φ W ∧
      ballCondExpect G s β M (R + (j + 1)) z
        (fun U ↦ ballCondExpect G s β M (R + j) z Φ U -
          ballCondExpect G s β M (R + (j + 1)) z Φ U) W = 0 :=
  ⟨ballCondExpect_tower G hs β (by omega) z hΦ W,
    ballCondExpect_increment_condMean_zero G hs β (by omega) z hΦ W⟩

/-- `K4`: the mean, the exterior and the null square. -/
theorem probe_k4_mean_exterior_nullsquare (β : ℝ)
    {Φ D : (Link4D (cube4 8) → SU2Group) → ℝ} (hΦ : Continuous Φ) (hD : Continuous D)
    {W₁ W₂ : Link4D (cube4 8) → SU2Group}
    (hW : ∀ e : Link4D (cube4 8), ¬ ballLinkPred 8 2 0 e → W₁ e = W₂ e)
    (h0 : ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
      (cube4 8) (fun U ↦ D U * D U) = 0) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β 8 2 0 Φ) =
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        Φ ∧
    ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2 0
        Φ W₁ =
      ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2 0
        Φ W₂ ∧
    D W₁ = 0 :=
  ⟨ymExpect4D_ballCondExpect_eq SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β 0 hΦ,
    ballCondExpect_congr_exterior SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 0 Φ hW,
    eq_zero_of_ymExpect4D_sq_eq_zero SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (cube4 8) hD h0 W₁⟩

end

end Aperanton.NestedBallConditionalTowerLaw4DProbe
