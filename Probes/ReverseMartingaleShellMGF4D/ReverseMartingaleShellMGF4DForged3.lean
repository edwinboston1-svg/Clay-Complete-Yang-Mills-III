/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ReverseMartingaleShellMGF4D

/-!
# Forged Control 3: Cutoff Ceiling `χ i U ≤ 1` Bent to `χ i U ≤ 2` in `RM5`

Countermodel: `n = 1`, `G_out = 1`, `Φ = 0`, `w = 0`, `φ = 0`, `χ 0 ≡ 2` gives `2 ≤ 1`, false.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.ReverseMartingaleShellMGF4D

example
    (χ : ℕ → (Link4D (cube4 4) → SU2Group) → ℝ)
    (hχ_cont : ∀ i < 1, Continuous (χ i))
    (hχ_nn : ∀ i < 1, ∀ U, 0 ≤ χ i U)
    (hχ_bad : ∀ i < 1, ∀ U, χ i U ≤ 2)
    (hχ_ext : ∀ i < 1, ∀ U₁ U₂ : Link4D (cube4 4) → SU2Group,
      (∀ e : Link4D (cube4 4), ¬ ballLinkPred 4 (1 + i + 1) 0 e → U₁ e = U₂ e) →
        χ i U₁ = χ i U₂)
    (hcond : ∀ i < 1, ∀ W : Link4D (cube4 4) → SU2Group,
      χ i W * ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) 0 4 (1 + i + 1) 0
        (fun U ↦ Real.exp ((0 : ℝ) *
          (ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) 0 4 (1 + i) 0
            (fun _ ↦ (0 : ℝ)) U -
            ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) 0 4 (1 + i + 1) 0
              (fun _ ↦ (0 : ℝ)) U))) W ≤
        χ i W * Real.exp 0) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 (cube4 4)
      (fun U ↦ (1 : ℝ) * (∏ i ∈ Finset.range 1, χ i U) *
        Real.exp (∑ i ∈ Finset.range 1, (0 : ℝ) *
          (ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) 0 4 (1 + i) 0
            (fun _ ↦ (0 : ℝ)) U -
            ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) 0 4 (1 + i + 1) 0
              (fun _ ↦ (0 : ℝ)) U))) ≤
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 (cube4 4) (fun _ ↦ (1 : ℝ)) *
        Real.exp (∑ _i ∈ Finset.range 1, (0 : ℝ)) :=
  ymExpect4D_exp_cutoff_shell_increments_le SU2Group
    (s := charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep) 0
    (M := 4) (0 : Site4D (cube4 4)) (Φ := fun _ ↦ (0 : ℝ)) continuous_const
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) χ 1 1
    (G_out := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl)
    hχ_cont hχ_nn hχ_bad hχ_ext hcond
