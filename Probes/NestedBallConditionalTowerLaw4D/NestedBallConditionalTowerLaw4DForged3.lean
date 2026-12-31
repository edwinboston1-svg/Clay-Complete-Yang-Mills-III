/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallConditionalTowerLaw4D

/-!
# Forged control 3: `W1` from agreement INSIDE the ball

`ballCondExpect_congr_exterior` asks the two configurations to agree on every link OUTSIDE the
ball. Here they agree on the links inside it.
-/
set_option autoImplicit false

namespace Aperanton.NestedBallConditionalTowerLaw4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D

noncomputable section

theorem forged3_exterior_law_from_agreement_inside
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) {W₁ W₂ : Link4D (cube4 M) → G}
    (hW_bad : ∀ e : Link4D (cube4 M), ballLinkPred M r z e → W₁ e = W₂ e) :
    ballCondExpect G s β M r z Φ W₁ = ballCondExpect G s β M r z Φ W₂ :=
  ballCondExpect_congr_exterior G s β (r := r) z Φ hW_bad

end

end Aperanton.NestedBallConditionalTowerLaw4DForged3
