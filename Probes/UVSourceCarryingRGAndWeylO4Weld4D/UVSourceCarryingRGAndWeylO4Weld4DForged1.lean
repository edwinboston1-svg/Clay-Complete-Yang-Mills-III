/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

set_option autoImplicit false

namespace Aperanton.UVSourceCarryingRGAndWeylO4Weld4DForged1

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

/-- Forged1 (lattice-measure control): weakens good-event pointwise domination `|X U| ≤ |Y U|` to
    `|X U| ≤ |Y U| + 1` (`hgood_bad`) on `linkHaar4D SU2Group (cube4 2)` in
    `goodEvent_subexp_moment_and_radius_suppression`. Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_linkHaar_goodEvent_shifted_domination
    {X Y : (Link4D (cube4 2) → SU2Group) → ℝ}
    (hX_int : Integrable (fun U ↦ |X U| ^ 2) (linkHaar4D SU2Group (cube4 2)))
    (hY_int : Integrable ((Set.univ : Set _).indicator fun U ↦ |Y U| ^ 2)
      (linkHaar4D SU2Group (cube4 2)))
    (hX_glob : ∀ U : Link4D (cube4 2) → SU2Group, |X U| ≤ 1)
    (hgood_bad : ∀ U ∈ (Set.univ : Set (Link4D (cube4 2) → SU2Group)), |X U| ≤ |Y U| + 1)
    (hY_mom : (∫ U, (Set.univ : Set _).indicator (fun V ↦ |Y V| ^ 2) U
        ∂(linkHaar4D SU2Group (cube4 2))) ≤ (1 : ℝ) ^ 2 * (Nat.factorial 2 : ℝ)) :
    (∫ U, |X U| ^ 2 ∂(linkHaar4D SU2Group (cube4 2))) ≤
      (1 : ℝ) ^ 2 * (Nat.factorial 2 : ℝ) +
        (1 : ℝ) ^ 2 * (linkHaar4D SU2Group (cube4 2)).real (Set.univ : Set _)ᶜ := by
  have : IsFiniteMeasure (linkHaar4D SU2Group (cube4 2)) := by
    unfold linkHaar4D; infer_instance
  have hf := @goodEvent_subexp_moment_and_radius_suppression.1
    (Link4D (cube4 2) → SU2Group) _ (linkHaar4D SU2Group (cube4 2)) inferInstance
    Set.univ MeasurableSet.univ X Y 1 1 2 zero_le_one hX_int hY_int hX_glob
  exact hf hgood_bad hY_mom

end Aperanton.UVSourceCarryingRGAndWeylO4Weld4DForged1
