/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallIncrementOrthogonality4D

/-!
# Forged control 2: `X2` with overlapping radius ranges

`ymExpect4D_increment_orthogonal` asks `R₁ ≤ r₂`: the second range starts where the first ends
or later. Here `r₂ ≤ R₁`.
-/
set_option autoImplicit false

namespace Aperanton.NestedBallIncrementOrthogonality4DForged2

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D

noncomputable section

theorem forged2_orthogonal_increments_over_overlapping_ranges
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r₁ R₁ r₂ R₂ : ℕ} [NeZero M]
    (h1 : r₁ ≤ R₁) (h12_bad : r₂ ≤ R₁) (h2 : r₂ ≤ R₂)
    (z : Site4D (cube4 M)) {Φ Ψ : (Link4D (cube4 M) → G) → ℝ}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M r₂ z Ψ U - ballCondExpect G s β M R₂ z Ψ U) *
        (ballCondExpect G s β M r₁ z Φ U - ballCondExpect G s β M R₁ z Φ U)) = 0 :=
  ymExpect4D_increment_orthogonal G hs β (r₁ := r₁) (R₁ := R₁) (r₂ := r₂) (R₂ := R₂)
    h1 h12_bad h2 z hΦ hΨ

end

end Aperanton.NestedBallIncrementOrthogonality4DForged2
