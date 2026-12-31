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

/- Forged4 (`MCTP2b`, on the joint trajectory measure of `SU2Group` over `cube4 2`): the two
   families compared on ONE side only on the good event, `g i p - ψ i p ≤ ε_good` in the place of
   `|g i p - ψ i p| ≤ ε_good`. With `ψ` far above `g` on the good event the difference of the two
   products is not small. Lean must refuse the application at that one argument.

   (Written on 2026-11-27 in the place of the control found here, which wrote the reversed
   relation `0 ≤ …` against a proved `… < 0` in a conclusion with no hypothesis; that text is kept
   in `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-27/probes_asfound/`.) -/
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
    (hgood_one_sided : ∀ (i : Fin 2) (p : JointTrajCfg SU2Group (cube4 2) 0),
      p ∈ G_good → g i p - ψ i p ≤ ε_good)
    (hp_le : jointTrajExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      aSeq β₀ (cube4 2) 0 (G_goodᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad) :
    |jointTrajExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        aSeq β₀ (cube4 2) 0 (fun p ↦ g 0 p * g 1 p) -
      jointTrajExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        aSeq β₀ (cube4 2) 0 (fun p ↦ ψ 0 p * ψ 1 p)| ≤
      2 * M_4 * ε_good + 2 * M_4 ^ 2 * Real.sqrt p_bad :=
  jointTrajExpect_pair_L4_goodEvent_le SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq aSeq β₀ (cube4 2) 0
    hg_cont hψ_cont G_good hG_meas (M_4 := M_4) (ε_good := ε_good) (p_bad := p_bad)
    hM4 hε hp hg4 hψ4 hgood_one_sided hp_le
