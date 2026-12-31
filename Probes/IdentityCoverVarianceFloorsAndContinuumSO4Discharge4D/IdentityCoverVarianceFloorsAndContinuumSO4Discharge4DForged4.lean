/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

/-!
# Forged Control 4 for `Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D`

Tests that `sun_fourSector_gram_and_filtration_weld` (`IVFS2c`) rejects weakening the strict
Gram off-diagonal margin `((D - 1 : ℕ) : ℝ) * ε_w < v_w` to `((D - 1 : ℕ) : ℝ) * ε_w
  ≤ v_w`,
paired with the compiled `D = 2` linear-dependence countermodel (`mvars=0`).

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4DForged4

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.WilsonTimeSymmetries4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

noncomputable section

local instance icnrForged4Side_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- Compiled countermodel: at `D = 2`, `v = ![(1 : ℂ), (1 : ℂ)]` satisfies `1 ≤ ‖v i‖
    ^ 2`,
    `‖⟪v i, v j⟫_ℂ‖ ≤ 1`, and `((2 - 1 : ℕ) : ℝ) * 1 ≤ 1`, yet fails
      `LinearIndependent ℂ v`. -/
theorem countermodel_nonstrict_gram_margin_dependent :
    (∀ i : Fin 2, (1 : ℝ) ≤ ‖(![(1 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) i‖ ^ 2) ∧
    (∀ i j : Fin 2, i ≠ j →
      ‖⟪(![(1 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) i,
        (![(1 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) j⟫_ℂ‖ ≤ 1) ∧
    (((2 - 1 : ℕ) : ℝ) * 1 ≤ 1) ∧
    ¬ LinearIndependent ℂ (![(1 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) := by
  refine ⟨fun i ↦ by fin_cases i <;> simp,
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp,
    by norm_num, ?_⟩
  intro hli
  have hinj := hli.injective
  have heq : (![(1 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) 0 = (![(1 : ℂ), (1 : ℂ)] : Fin 2 →
    ℂ) 1 := rfl
  have h01 : (0 : Fin 2) = 1 := hinj heq
  cases h01

/-- Deliberately forged invocation: weakens `((D - 1 : ℕ) : ℝ) * ε_w < v_w` to
    `((D - 1 : ℕ) : ℝ) * ε_w ≤ v_w` in `sun_fourSector_gram_and_filtration_weld`.
    Must be rejected by the Lean kernel with `mvars=0`. -/
theorem forged4_nonstrict_gram_margin_refused
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ch : FullChannelIdx4D → SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (hsep_bent : ∀ D : ℕ,
      ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ) (v_w ε_w v_p ε_p : ℝ),
        (∀ i : Fin D,
          v_w ≤ ‖ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
        (∀ i j : Fin D, i ≠ j →
          ‖⟪ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
            ch (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ ≤ ε_w) ∧
        ((D - 1 : ℕ) : ℝ) * ε_w ≤ v_w ∧
        (∀ i : Fin D,
          v_p ≤ ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2) ∧
        (∀ i j : Fin D, i ≠ j →
          ‖⟪ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
            ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ ≤
              ε_p) ∧
        ((D - 1 : ℕ) : ℝ) * ε_p < v_p) :
    ∀ (m : ℕ) (i : Fin 4),
      ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (sunPrimaryFourObs 3 (Nat.le_succ 2) (twoLoopTorusSide M₁ K m) (β_sc m) i) = 0 ∧
      ∑ j ∈ Finset.univ.erase i,
        |ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦
            sunPrimaryFourObs 3 (Nat.le_succ 2) (twoLoopTorusSide M₁ K m) (β_sc m) i U *
              sunPrimaryFourObs 3 (Nat.le_succ 2) (twoLoopTorusSide M₁ K m) (β_sc m) j U)| <
        ymExpect4D SU3Group (sunGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦
            (sunPrimaryFourObs 3 (Nat.le_succ 2) (twoLoopTorusSide M₁ K m) (β_sc m) i U) ^ 2) :=
  (sun_fourSector_gram_and_filtration_weld 3 (Nat.le_succ 2) M₁ K β_sc ch hsep_bent).1

end

end Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4DForged4
