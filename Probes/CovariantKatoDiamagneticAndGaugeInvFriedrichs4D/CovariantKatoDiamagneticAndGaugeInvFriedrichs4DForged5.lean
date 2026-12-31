import Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

set_option autoImplicit false

namespace Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged5

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

-- Forged 5 (written 2026-12-02): ONE HYPOTHESIS of `MO-GI1b` is bent and handed to the
-- module's own row. The row asks the weight `W_B` to be invariant under every gauge
-- transformation that is trivial outside the interior sites of the patch; here it is asked to
-- be invariant under the gauge transformations that are trivial at EVERY site, which every
-- weight is (`bent_hypothesis_of_forged5_holds` of the second positive text). The second
-- control of the landing hands `rfl : 1 = 1` at this place, a term of another type. The unbent
-- copy is `unbent_forged2_5` of the second positive text.
theorem forged_condExpSub_closure_from_invariance_under_the_trivial_gauge_only
    (W_B g : (dressedCubePatch4D (N := fun _ ↦ 4) 2 0 → SU2Group) → ℝ)
    (A : Finset (dressedCubePatch4D (N := fun _ ↦ 4) 2 0))
    (hW_bent : ∀ (γ : Site4D (fun _ : Fin 4 ↦ 4) → SU2Group),
      (∀ z : Site4D (fun _ : Fin 4 ↦ 4), γ z = 1) →
      ∀ (ω : Link4D (fun _ : Fin 4 ↦ 4) → SU2Group)
        (τ : dressedCubePatch4D (N := fun _ ↦ 4) 2 0 → SU2Group),
        W_B (fun b ↦ (gaugeTransform4D γ (patchUpdate ω τ)) b.1) = W_B τ)
    (hg : IsInteriorPatchGaugeInvariant (N := fun _ ↦ 4) (G := SU2Group) 2 0 g) :
    IsInteriorPatchGaugeInvariant (N := fun _ ↦ 4) (G := SU2Group) 2 0
      (condExpSub (probHaar SU2Group) W_B A g) :=
  condExpSub_preserves_isInteriorPatchGaugeInvariant
    (N := fun _ ↦ 4) (G := SU2Group) 2 0 (W_B := W_B) hW_bent A (g := g) hg

end Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged5
