/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallIncrementOrthogonality4D

/-!
# Forged control 1: `X1` with a factor that reads the exterior of the SMALLER ball

`ymExpect4D_mul_increment_eq_zero` asks the factor `G_ext` to read the exterior of the ball of
radius `R` only. Here it is asked to read the exterior of the ball of radius `r` only, so it may
read the shell between the two balls: a bent locality hypothesis.
-/
set_option autoImplicit false

namespace Aperanton.NestedBallIncrementOrthogonality4DForged1

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D

noncomputable section

theorem forged1_orthogonal_to_a_factor_reading_the_shell
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {G_ext : (Link4D (cube4 M) → G) → ℝ} (hG : Continuous G_ext)
    (hG_ext_bad : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r z e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ G_ext U *
        (ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U)) = 0 :=
  ymExpect4D_mul_increment_eq_zero G hs β (r := r) (R := R) hrR z hΦ hG hG_ext_bad

end

end Aperanton.NestedBallIncrementOrthogonality4DForged1
