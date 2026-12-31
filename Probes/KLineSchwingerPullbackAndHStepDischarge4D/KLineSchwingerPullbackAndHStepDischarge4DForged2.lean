import Aperanton.KLineSchwingerPullbackAndHStepDischarge4D

set_option autoImplicit false

namespace Aperanton.Probes.KLineSchwingerPullbackAndHStepDischarge4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KLineSchwingerPullbackAndHStepDischarge4D
open MeasureTheory

/-- **Forged2 (the coarse large-field tail allowed to be the whole mass).** `KHSW1`
(`ymExpect4D_markovPullback_eq_eff_and_scaleFree_logRatio_transfer`) on `SUNGroup 3` with the
hypothesis `δ_2 < 1` bent to `δ_2 ≤ 1`, handed to the library statement itself.

The bent statement is false (argued, not compiled).  Take `δ_2 = 1`, `δ_1 = 0`,
`Ω_c = Set.univ`, `β_c = 0`, and a kernel `K U V = k V` with `k` a positive continuous density
of total mass `1` that sits near one configuration `V₀`.  The effective weight is then a
positive multiple of `k`, the Wilson weight at coupling zero is `1`, and both are continuous and
positive on a compact space, so `hmatch` holds on all of `Ω_c` for `η` large; both large-field
integrals are over the empty set.  With `δ_2 = 1` the quotient in the bound is a division by
zero, which is `0`, so the conclusion would read `|E_k O - E_Haar O| ≤ B_O`; an observable `O`
with `|O| ≤ 1`, near `1` around `V₀` and near `-1` on most of the Haar mass makes the left
side close to `2`.

Must be rejected, with one type mismatch at the bent hypothesis.

Rewritten 2026-12-01.  The control found beside the module handed `δ_2 ≤ 1` to a local function
that the control itself had typed with `δ_2 < 1`, so its refusal did not depend on the library
statement; that text is in git at `b27fb9bab7`. -/
theorem forged2_weakens_delta2_lt_one_su3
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
    (hδ1_nn : 0 ≤ δ_1) (hδ1_lt : δ_1 < 1) (hδ2_nn : 0 ≤ δ_2) (hδ2_bad : δ_2 ≤ 1)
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
      hK_markov O hO_cont (B_O := B_O) hB_nn hO_bd Ω_c hΩ_meas
      (c_0 := c_0) (η := η) (δ_1 := δ_1) (δ_2 := δ_2) hc0_pos hη_nn hδ1_nn hδ1_lt hδ2_nn
      hδ2_bad hmatch hlf_eff hlf_c).2

end Aperanton.Probes.KLineSchwingerPullbackAndHStepDischarge4D
