import Aperanton.KLineSchwingerPullbackAndHStepDischarge4D

set_option autoImplicit false

namespace Aperanton.Probes.KLineSchwingerPullbackAndHStepDischarge4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KLineSchwingerPullbackAndHStepDischarge4D
open MeasureTheory

/-- **Forged1 (the mass of the blocking kernel).** `KHSW1`
(`ymExpect4D_markovPullback_eq_eff_and_scaleFree_logRatio_transfer`) on `SUNGroup 3` with the
Markov normalisation of the kernel bent from `= 1` to `= 2`.

The bent statement is false (argued, not compiled).  Take `K ≡ 2`, `β_c = 0`, `O ≡ 1`,
`B_O = 1`, `Ω_c = Set.univ`, `c_0 = 2 * wilsonPartition4D … β_f N_f`, `η = δ_1 = δ_2 = 0`.
The effective weight `markovBlockedEffBoltzmann4D` is then the constant `c_0`, and the Wilson
weight at coupling zero is `1`, so `hmatch` holds with equality.  Both large-field integrals are
over the empty set.  The pulled-back observable `markovPullbackObs4D` is the constant `2`, so the
conclusion would read `|2 - 1| ≤ 1 * 0`.

Must be rejected, with one type mismatch at the bent hypothesis.

Rewritten 2026-11-28.  The control found beside the module left the hypothesis out and put
`rfl : (1 : ℝ) = 1` in its place; that text is in git at `b27fb9bab7`. -/
theorem forged1_markov_mass_two_su3
    {N_f N_c : Fin 4 → ℕ} [∀ μ, NeZero (N_f μ)] [∀ μ, NeZero (N_c μ)]
    (β_f β_c : ℝ)
    (K : (Link4D N_f → SUNGroup 3) → (Link4D N_c → SUNGroup 3) → ℝ)
    (hK_cont : Continuous (fun p :
      (Link4D N_f → SUNGroup 3) × (Link4D N_c → SUNGroup 3) ↦ K p.1 p.2))
    (hK_nn : ∀ U V, 0 ≤ K U V)
    (hK_markov2 : ∀ U : Link4D N_f → SUNGroup 3,
      ∫ V : Link4D N_c → SUNGroup 3, K U V ∂(linkHaar4D (SUNGroup 3) N_c) = 2)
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
      (N_f := N_f) (N_c := N_c)
      su3IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β_f β_c K hK_cont hK_nn
      hK_markov2 O hO_cont (B_O := B_O) hB_nn hO_bd Ω_c hΩ_meas
      (c_0 := c_0) (η := η) (δ_1 := δ_1) (δ_2 := δ_2) hc0_pos hη_nn hδ1_nn hδ1_lt hδ2_nn
      hδ2_lt hmatch hlf_eff hlf_c).2

end Aperanton.Probes.KLineSchwingerPullbackAndHStepDischarge4D
