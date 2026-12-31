/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoPointTruncatedBoundByConditionalVariance4D

/-!
# Forged control 1: `C1` at a separation one step too small

`abs_ymExpect4D_centred_pair_le_condSecondMoment` asks `4 * R + 3 ≤ torusInfDist M x y`. Here
only `4 * R + 2 ≤ torusInfDist M x y`.
-/
set_option autoImplicit false

namespace Aperanton.TwoPointTruncatedBoundByConditionalVariance4DForged1

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.TwoPointTruncatedBoundByConditionalVariance4D

noncomputable section

theorem forged1_two_point_at_a_smaller_separation
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R r_loc : ℕ} [NeZero M] (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (x y : Site4D (cube4 M)) (hsep_bad : 4 * R + 2 ≤ torusInfDist M x y)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ z : Site4D (cube4 M), Continuous (ψ z))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    (hψ_loc : ∀ (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ z U₁ = ψ z U₂) :
    |ymExpect4D G s β (cube4 M)
        (fun U ↦ centred s β (cube4 M) ψ x U * centred s β (cube4 M) ψ y U)| ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M R 0 (ψ 0) U - fieldMean s β (cube4 M) ψ) ^ 2) :=
  abs_ymExpect4D_centred_pair_le_condSecondMoment G hs β hR hr_le x y hsep_bad ψ
    hψ_cont hψ_shift hψ_loc

end

end Aperanton.TwoPointTruncatedBoundByConditionalVariance4DForged1
