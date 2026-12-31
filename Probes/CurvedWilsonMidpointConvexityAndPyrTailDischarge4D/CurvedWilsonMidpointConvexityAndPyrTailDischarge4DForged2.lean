/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

/-!
# Forged Control 2 for `Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D`

Staked in `STAKE_WAVE9_CWMP.md`: relaxes the weak-coupling threshold `β_0 ≤ β` to `0 ≤ β`
in the `r_sf = c_0 / Real.sqrt β` curved Wilson midpoint convexity theorem (`CWMP1b`,
`forestBall_poincare_and_curved_wilson_cube_midpoint_convex`) and passes `hβ_ge` directly.
Must fail with `errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4DForged2

open Set Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.LieExpHaarJacobian4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.RegionConditionalExpectation4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

theorem forged2_curved_wilson_midpoint_with_nonneg_beta
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (R : ℕ) {c_0 : ℝ} (hc_0 : 0 < c_0) :
    ∃ β_0 : ℝ, 0 < β_0 ∧
      ∀ {M : ℕ} [NeZero M], 2 * R + 2 < M → ∀ (z : Site4D (cube4 M))
        {β : ℝ} (W_ext : Link4D (cube4 M) → carrierRange L),
        0 ≤ β →
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e →
          frobNorm ((W_ext e).1.1 - 1) ≤ 2 * (c_0 / Real.sqrt β)) →
        ∀ x y : Fin (dynBallLinkCount M R z *
            lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)) →
          (∀ i, y i ∈ Set.Icc (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)) →
          curvedBallCubeNegLogDensity L β M R z W_ext (fun i ↦ (x i + y i) / 2) ≤
            (curvedBallCubeNegLogDensity L β M R z W_ext x +
              curvedBallCubeNegLogDensity L β M R z W_ext y) / 2 -
              (1 / 16 : ℝ) * flatMaxwellQuadForm L β M R z (x - y) := by
  obtain ⟨_, _, _, _, _, _, _, hweak⟩ :=
    forestBall_poincare_and_curved_wilson_cube_midpoint_convex L
  obtain ⟨β_0, hβ0, hmid⟩ := hweak R hc_0
  refine ⟨β_0, hβ0, ?_⟩
  intro M _ hM z β W_ext hβ_ge hW_ext x y hx hy
  exact hmid (M := M) hM z (β := β) W_ext hβ_ge hW_ext x y hx hy

end Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4DForged2
