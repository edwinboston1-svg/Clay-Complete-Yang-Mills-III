/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D

/- Forged1 (`MCTP2b`, on the joint trajectory measure of `SU2Group` over `cube4 2`): the
   probability bounded is that of the GOOD event, `G_good.indicator`, in the place of the bad
   event `G_goodᶜ.indicator`. Countermodel: `G_good` empty (so nothing is asked on it and its
   probability is `0`), `p_bad = 0`, `ε_good = 0`, `g` the constant `1`, `ψ` the constant `0`,
   `M_4 = 1`: the left side is `1` and the right side is `0`.
   Lean must refuse the application at that one argument.

   (Written on 2026-11-27 in the place of the control found here, which weakened `0 < M_4` to
   `0 ≤ M_4`: at `M_4 = 0` the fourth moments vanish, the continuous functions `g`, `ψ` vanish,
   and the statement holds, so that control refuted nothing. That text is kept in
   `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-27/probes_asfound/`.) -/
example [∀ μ, NeZero (cube4 2 μ)] (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {g ψ : Fin 2 → JointTrajCfg SU2Group (cube4 2) 0 → ℝ}
    (hg_cont : ∀ i : Fin 2, Continuous (g i))
    (hψ_cont : ∀ i : Fin 2, Continuous (ψ i))
    (G_good : Set (JointTrajCfg SU2Group (cube4 2) 0)) (hG_meas : MeasurableSet G_good)
    {M_4 ε_good p_bad : ℝ} (hM4 : 0 < M_4) (hε : 0 ≤ ε_good) (hp : 0 ≤ p_bad)
    (hg4 : ∀ i : Fin 2,
      jointTrajExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        aSeq β₀ (cube4 2) 0 (fun p ↦ (g i p) ^ 4) ≤ M_4 ^ 4)
    (hψ4 : ∀ i : Fin 2,
      jointTrajExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        aSeq β₀ (cube4 2) 0 (fun p ↦ (ψ i p) ^ 4) ≤ M_4 ^ 4)
    (hgood : ∀ (i : Fin 2) (p : JointTrajCfg SU2Group (cube4 2) 0),
      p ∈ G_good → |g i p - ψ i p| ≤ ε_good)
    (hp_of_the_good_event :
      jointTrajExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        aSeq β₀ (cube4 2) 0 (G_good.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad) :
    |jointTrajExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        aSeq β₀ (cube4 2) 0 (fun p ↦ g 0 p * g 1 p) -
      jointTrajExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        aSeq β₀ (cube4 2) 0 (fun p ↦ ψ 0 p * ψ 1 p)| ≤
      2 * M_4 * ε_good + 2 * M_4 ^ 2 * Real.sqrt p_bad :=
  jointTrajExpect_pair_L4_goodEvent_le SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq aSeq β₀ (cube4 2) 0
    hg_cont hψ_cont G_good hG_meas (M_4 := M_4) (ε_good := ε_good) (p_bad := p_bad)
    hM4 hε hp hg4 hψ4 hgood hp_of_the_good_event
