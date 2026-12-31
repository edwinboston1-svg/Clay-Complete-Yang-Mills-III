/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

/-!
# Forged control 2: `RP1` with `V j W` instead of `V (j + 1) W` on the conditional shell step

`ymExpect4D_indicator_exp_riccati_potential_le` asks `ballCondExpect (r (j + 1)) z (exp (... + V j))
W ≤ exp (v j + V (j + 1) W)` so that `V j` telescopes to `V n`. Countermodel when replaced by
`V j W`: take `n = 1`, `t = 0`, `v 0 = 0`, `E_sh 0 = Set.univ`, `V 0 _ = 1`, `V 1 _ = 0`; the bent
premise `e ≤ e` holds trivially, while the conclusion asserts `e ≤ 1`.
-/
set_option autoImplicit false

namespace Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4DForged2

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

noncomputable section

theorem forged2_riccati_non_telescoping_potential
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (n : ℕ) (r : ℕ → ℕ) (hr : ∀ j < n, r j ≤ r (j + 1))
    (w v : ℕ → ℝ) (t : ℝ)
    (H_out : (Link4D (cube4 M) → G) → ℝ) (hH_cont : Continuous H_out)
    (hH_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r n) z e → U₁ e = U₂ e) → H_out U₁ = H_out U₂)
    (V : ℕ → (Link4D (cube4 M) → G) → ℝ) (hV_cont : ∀ j ≤ n, Continuous (V j))
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ j < n, MeasurableSet (E_sh j))
    (hE_ext : ∀ j < n, ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r (j + 1)) z e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh j ↔ U₂ ∈ E_sh j))
    (hshell_bad : ∀ j < n, ∀ W ∈ E_sh j,
      ballCondExpect G s β M (r (j + 1)) z
        (fun U ↦ Real.exp ((t * w j) * ballIncrement G s β M (r j) (r (j + 1)) z Φ U +
          V j U)) W ≤ Real.exp (v j + V j W)) :
    ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range n, E_sh j).indicator
          (fun U ↦ Real.exp (t * (H_out U +
            ∑ j ∈ Finset.range n,
              w j * ballIncrement G s β M (r j) (r (j + 1)) z Φ U) + V 0 U))) ≤
      Real.exp (∑ j ∈ Finset.range n, v j) *
        ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * H_out U + V n U)) := by
  have h := ymExpect4D_indicator_exp_riccati_potential_le G hs β (M := M) z hΦ n r hr w v t
    H_out hH_cont hH_ext V hV_cont E_sh hE_meas hE_ext
  exact h hshell_bad

end

end Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4DForged2
