/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KLineSchwingerPullbackAndHStepDischarge4D

set_option autoImplicit false

namespace Aperanton.Probes.KLineSchwingerPullbackAndHStepDischarge4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe
open Aperanton.UniqueCauchyLimitAndFlow4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KLineSchwingerPullbackAndHStepDischarge4D
open MeasureTheory Filter Topology

/-- Positive probe 1 (`KHSW1` scale-free Markov transfer on `SUNGroup 3` `linkHaar4D`). -/
theorem probe_khsw_scaleFree_transfer_su3
    {N_f N_c : Fin 4 → ℕ} [∀ μ, NeZero (N_f μ)] [∀ μ, NeZero (N_c μ)]
    (β_f β_c : ℝ)
    (K : (Link4D N_f → SUNGroup 3) → (Link4D N_c → SUNGroup 3) → ℝ)
    (hK_cont : Continuous (fun p :
      (Link4D N_f → SUNGroup 3) × (Link4D N_c → SUNGroup 3) ↦ K p.1 p.2))
    (hK_nn : ∀ U V, 0 ≤ K U V)
    (hK_markov : ∀ U : Link4D N_f → SUNGroup 3,
      ∫ V : Link4D N_c → SUNGroup 3, K U V ∂(linkHaar4D (SUNGroup 3) N_c) = 1)
    (O : (Link4D N_c → SUNGroup 3) → ℝ) (hO_cont : Continuous O)
    {B_O : ℝ} (hB_nn : 0 ≤ B_O) (hO_bd : ∀ V, |O V| ≤ B_O)
    (Ω_c : Set (Link4D N_c → SUNGroup 3)) (hΩ_meas : MeasurableSet Ω_c)
    {c_0 η δ_1 δ_2 : ℝ} (hc0_pos : 0 < c_0) (hη_nn : 0 ≤ η)
    (hδ1_nn : 0 ≤ δ_1) (hδ1_lt : δ_1 < 1) (hδ2_nn : 0 ≤ δ_2) (hδ2_lt : δ_2 < 1)
    (hmatch : ∀ V ∈ Ω_c,
      Real.exp (-η) * (c_0 *
        wilsonBoltzmann4D su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c V) ≤
        markovBlockedEffBoltzmann4D (SUNGroup 3)
          su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f K V ∧
      markovBlockedEffBoltzmann4D (SUNGroup 3)
          su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f K V ≤
        Real.exp η * (c_0 *
          wilsonBoltzmann4D su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c V))
    (hlf_eff : (∫ V in Ω_cᶜ,
        markovBlockedEffBoltzmann4D (SUNGroup 3)
          su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f K V
          ∂(linkHaar4D (SUNGroup 3) N_c)) /
        wilsonPartition4D (SUNGroup 3)
          su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f N_f ≤ δ_1)
    (hlf_c : (∫ V in Ω_cᶜ,
        wilsonBoltzmann4D su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c V
          ∂(linkHaar4D (SUNGroup 3) N_c)) /
        wilsonPartition4D (SUNGroup 3)
          su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c N_c ≤ δ_2) :
    |ymExpect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f N_f
        (markovPullbackObs4D (SUNGroup 3) K O) -
      ymExpect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c N_c O| ≤
      B_O * ((Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) + 2 * δ_1 + δ_2) :=
  (ymExpect4D_markovPullback_eq_eff_and_scaleFree_logRatio_transfer (SUNGroup 3)
    su3IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β_f β_c K hK_cont hK_nn
    hK_markov O hO_cont hB_nn hO_bd Ω_c hΩ_meas hc0_pos hη_nn hδ1_nn hδ1_lt hδ2_nn hδ2_lt
    hmatch hlf_eff hlf_c).2

/-- Positive probe 2 (`KHSW2b` + `KHSW4a` Symanzik domination & non-summable log foil). -/
theorem probe_khsw_symanzik_and_foil (q : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ m : ℕ,
      C * symanzikUVWeight q ((1 / 3 : ℝ) ^ m) <
        1 / (1 + |Real.log ((1 / 3 : ℝ) ^ m)|) :=
  khsw_nonSummable_log_remainder_refuses_symanzik_hstep_foil q hC

end Aperanton.Probes.KLineSchwingerPullbackAndHStepDischarge4D
