/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedFibreAndCoarseCumulant4D

/-!
# Forged Probe 4: Omitted Factor `2 *` in Trajectory Tail Bound `2 * B_raw * P_V(G_goodᶜ)`
# (`LEAN_RC=1`)

Claims `(pyrCollarOsc_and_goodEvent_deviation_le ...).2.2.2` bounds
`|pyrCondExpect ... - iterCondExpect ...|` by `ε_osc + B_raw * iterTrajExpect ...` instead of
`ε_osc + 2 * B_raw * iterTrajExpect ...` (must fail with a type mismatch).
-/

set_option autoImplicit false

open Set MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D

theorem forged4_omitted_two_in_trajectory_tail_bound
    (G : Type*) [i1 : Group G] [i2 : TopologicalSpace G] [i3 : IsTopologicalGroup G]
    [i4 : CompactSpace G] [i5 : T2Space G] [i6 : SecondCountableTopology G]
    [i7 : MeasurableSpace G] [i8 : BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [iM : NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ U₁ U₂ : Link4D (scaleBox4D r (cube4 M)) → G,
      (∀ e : Link4D (scaleBox4D r (cube4 M)),
        torusInfDist M z (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) → F U₁ = F U₂)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G)
    (G_good : Set (TrajLink4D (cube4 M) r → G)) (hG_meas : MeasurableSet G_good)
    {B_raw ε_osc : ℝ} (hB_nn : 0 ≤ B_raw) (hε_nn : 0 ≤ ε_osc)
    (hF_bdd : ∀ U, |F U| ≤ B_raw)
    (hgood : ∀ ω' ∈ G_good,
      |pyrCondExpect G s aSeq β₀ M r R z F V ω -
        pyrCondExpect G s aSeq β₀ M r R z F V ω'| ≤ ε_osc) :
    |pyrCondExpect G s aSeq β₀ M r R z F V ω -
        iterCondExpect G s aSeq β₀ (cube4 M) r F V| ≤
      ε_osc + B_raw *
        iterTrajExpect G s aSeq β₀ (cube4 M) r V
          (Set.indicator G_goodᶜ (fun _ ↦ (1 : ℝ))) :=
  (@pyrCollarOsc_and_goodEvent_deviation_le G i1 i2 i3 i4 i5 i6 i7 i8 s hs aSeq β₀ M r R iM z F hF
    hF_loc V ω).2.2.2 G_good hG_meas hB_nn hε_nn hF_bdd hgood
