/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D

/-!
# Forged control 3: `SH2` past the Bernstein `χ²` pole (`|t| * b ≤ 2` instead of `|t| * b < 1`)

`ballCondExpect_exp_ballIncrement_le_of_bernstein_moments` asks `|t| * b < 1`. At `|t| * b = 2`
(`b > 0`, `v > 0`), `1 + t ^ 2 * v ^ 2 / (2 * (1 - |t| * b)) = 1 - t ^ 2 * v ^ 2 / 2`, which falls
below `1 ≤ ballCondExpect r₂ z (exp (t * Δ)) W` (`MJ1` + `W4`).
-/
set_option autoImplicit false

namespace Aperanton.NestedBallMartingaleMGFAndShellVariance4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D

noncomputable section

theorem forged3_bernstein_past_pole
    (G : Type) [instG : Group G] [instTop : TopologicalSpace G]
    [instTG : IsTopologicalGroup G] [instComp : CompactSpace G]
    [instT2 : T2Space G] [instSC : SecondCountableTopology G]
    [instMeas : MeasurableSpace G] [instBor : BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r₁ r₂ : ℕ} [instNe : NeZero M] (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hB₀ : 0 ≤ B_Φ) (hΦ_bdd : ∀ U, |Φ U| ≤ B_Φ)
    {v b t : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b) (htb_bad : |t| * b ≤ 2)
    (W : Link4D (cube4 M) → G)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      ballCondExpect G s β M r₂ z
        (fun V ↦ |ballIncrement G s β M r₁ r₂ z Φ V| ^ k) W ≤
          ((k.factorial : ℝ) / 2) * v ^ 2 * b ^ (k - 2)) :
    ballCondExpect G s β M r₂ z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) W ≤
      1 + t ^ 2 * v ^ 2 / (2 * (1 - |t| * b)) ∧
    ballCondExpect G s β M r₂ z
        (fun V ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ V)) W ≤
      Real.exp (t ^ 2 * v ^ 2 / (2 * (1 - |t| * b))) :=
  @ballCondExpect_exp_ballIncrement_le_of_bernstein_moments.{0} G instG instTop instTG instComp
    instT2 instSC instMeas instBor s hs β M r₁ r₂ instNe hr z Φ hΦ B_Φ hB₀ hΦ_bdd v b t hv hb
    htb_bad W hmom

end

end Aperanton.NestedBallMartingaleMGFAndShellVariance4DForged3
