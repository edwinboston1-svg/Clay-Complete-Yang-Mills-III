/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

/-!
# Forged control 4: `RP2` with Riccati shell variance `(C_sh / r ^ 3) ^ 2` vs `(C_sh / r ^ 4) ^ 2`

`ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff` asks conditional Riccati shell step
`exp ((1 / 2) * (C_sh / r ^ 4) ^ 2 * t ^ 2 + V (2 * r) W)` under `ballCondExpect`. Replacing
`r ^ 4` by `r ^ 3` fails already on `R = 1`, `R_cut = 4` (`K = 2` dyadic steps), where
`(1 / 1 ^ 3) ^ 2 + (1 / 2 ^ 3) ^ 2 = 65 / 64 > 256 / 255`.
-/
set_option autoImplicit false

namespace Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4DForged4

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

noncomputable section

theorem forged4_riccati_cubic_shell_variance_on_lattice_measure
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R R_cut : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (c C_sh t : ℝ)
    (V : ℕ → (Link4D (cube4 M) → G) → ℝ)
    (hV_cont : ∀ r : ℕ, R ≤ r → Continuous (V r))
    (hV_init : ∀ U : Link4D (cube4 M) → G, V R U = 0)
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ r : ℕ, R ≤ r → r < R_cut → MeasurableSet (E_sh r))
    (hE_ext : ∀ r : ℕ, R ≤ r → r < R_cut → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r))
    (hshell_bad : ∀ r : ℕ, R ≤ r → r < R_cut → ∀ W ∈ E_sh r,
      ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ U + V r U)) W ≤
          Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 3) ^ 2 * t ^ 2 + V (2 * r) W)) :
    let K := dyadicStepsTo R hR R_cut
    ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range K, E_sh (2 ^ j * R)).indicator
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U - c)))) ≤
      Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M (2 ^ K * R) z Φ U - c) +
            V (2 ^ K * R) U)) :=
  ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff G hs β (R := R) (R_cut := R_cut) hR z hΦ c
    C_sh t V hV_cont hV_init E_sh hE_meas hE_ext hshell_bad

end

end Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4DForged4
