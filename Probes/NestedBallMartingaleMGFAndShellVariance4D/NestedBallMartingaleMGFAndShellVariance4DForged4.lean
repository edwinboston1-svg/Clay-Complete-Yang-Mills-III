/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D

/-!
# Forged control 4: `MM4` with shell variance `C_sh / r ^ 3` instead of `C_sh / r ^ 4`

`ymExpect4D_exp_abs_of_dyadic_shell_events` asks conditional shell variance `(C_sh / r ^ 4) ^ 2`
under Wilson's conditional measure `ballCondExpect`. Replacing `r ^ 4` by `r ^ 3` fails at
`a = C_sh⁻¹ * R ^ 4`, where `(C_sh / R ^ 3) ^ 2 * a ^ 2 = R ^ 2` diverges with `R` instead of
being bounded by `1`.
-/
set_option autoImplicit false

namespace Aperanton.NestedBallMartingaleMGFAndShellVariance4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D

noncomputable section

theorem forged4_cubic_shell_scaling_on_lattice_measure
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {C_sh a M_bad : ℝ} (hC_sh : 0 ≤ C_sh) (ha : 0 ≤ a) (haC : a * C_sh ≤ (R : ℝ) ^ 4)
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ r : ℕ, R ≤ r → r < M → MeasurableSet (E_sh r))
    (hE_ext : ∀ r : ℕ, R ≤ r → r < M → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r))
    (hshell_bad : ∀ r : ℕ, R ≤ r → r < M → ∀ {t : ℝ}, |t| * C_sh ≤ (r : ℝ) ^ 4 →
      ∀ W ∈ E_sh r,
        ballCondExpect G s β M (2 * r) z
          (fun V ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ V)) W ≤
            Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 3) ^ 2 * t ^ 2))
    (hbad : ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range (dyadicStepsTo R hR M), E_sh (2 ^ j * R))ᶜ.indicator
          (fun U ↦ Real.exp (a * |ballCondExpect G s β M R z Φ U -
            ymExpect4D G s β (cube4 M) Φ|))) ≤ M_bad) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |ballCondExpect G s β M R z Φ U -
          ymExpect4D G s β (cube4 M) Φ|)) ≤ 4 + M_bad :=
  ymExpect4D_exp_abs_of_dyadic_shell_events G hs β (R := R) hR z hΦ hC_sh ha haC E_sh hE_meas
    hE_ext hshell_bad hbad

end

end Aperanton.NestedBallMartingaleMGFAndShellVariance4DForged4
