/-
  Aperanton/CentreFluxSU2Hot4D.lean -- FOR SU(2), THE HOT GROWTH OF THE SWAP DEFECT IS THE NEUTRAL
  SECTOR'S, AND NOT THE FLUX'S.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 33 (staked on 2026-11-17 at 11:29 EST, commit 9f3833c648), nodes HN1 and HN2.

  SU(2); THE HOT END; NO COLD BOX.  `Aperanton.HotOrbitAndSoftBlock4D.su2_exp_swapDefect_ge_three_halves`
  (desk `agy-r2`, commit a82eddc9dc; HB2) gives, at every side `L > 0`, a constant `c > 0` with
  `c β √β ≤ exp (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L)` at every `β ≥ 1`.  The
  finite foil has no such growth.  With the split of `Aperanton.CentreFluxSU2Sectors4D`
  (`Asu2 = D₀ + B`, `B ≤ 2 log 8`):

  HN1.  `su2NeutralDefect_hot`: at every side there is `c > 0` with
        `c β √β ≤ exp (su2NeutralDefect β L)` at every `β ≥ 1`.
  HN2.  `su2FluxBracket_exp_le` (`exp (su2FluxBracket β L) ≤ 64` at every `β`) and
        `su2FluxBracket_not_hot` (there is no such `c` for the bracket of the flux ratios).

  WHAT THIS IS NOT.  Nothing below the hot end, and no upper bound of the neutral defect.  `(UNB)`
  is not proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.HotOrbitAndSoftBlock4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.CentreFluxSU2Hot4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D

noncomputable section

/-- **K-HN1**: `exp (2 log 8) = 64`. -/
theorem exp_two_log_eight : Real.exp (2 * Real.log 8) = 64 := by
  rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]
  norm_num

/-- **HN2**: the exponential of the bracket of the flux ratios of SU(2) is at most `64`, at every
coupling and side. -/
theorem su2FluxBracket_exp_le (β : ℝ) (L : ℕ) [NeZero L] :
    Real.exp (su2FluxBracket β L) ≤ 64 :=
  calc Real.exp (su2FluxBracket β L)
      ≤ Real.exp (2 * Real.log 8) :=
        Real.exp_le_exp.mpr (su2FluxBracket_le_two_log_eight β L)
    _ = 64 := exp_two_log_eight

/-- **HN1, THE HOT GROWTH IS THE NEUTRAL SECTOR'S**: at every side there is `c > 0` with
`c β √β ≤ exp (su2NeutralDefect β L)` at every `β ≥ 1`. -/
theorem su2NeutralDefect_hot (L : ℕ) [NeZero L] :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 1 ≤ β →
      c * β * Real.sqrt β ≤ Real.exp (su2NeutralDefect β L) := by
  obtain ⟨c, hc, h⟩ := Aperanton.HotOrbitAndSoftBlock4D.su2_exp_swapDefect_ge_three_halves
    (L := L) (Nat.pos_of_ne_zero (NeZero.ne L))
  refine ⟨c / 64, by positivity, fun β hβ ↦ ?_⟩
  have hβ0 : (0 : ℝ) ≤ β := by linarith
  have hA := h β hβ
  have hsplit := Asu2_eq_neutral_add_flux hβ0 L
  rw [wilsonPlaq_eq_charPlaq] at hsplit
  rw [hsplit, Real.exp_add] at hA
  have hB := su2FluxBracket_exp_le β L
  have hD := Real.exp_pos (su2NeutralDefect β L)
  have h64 : c * β * Real.sqrt β ≤ Real.exp (su2NeutralDefect β L) * 64 :=
    hA.trans (mul_le_mul_of_nonneg_left hB hD.le)
  calc c / 64 * β * Real.sqrt β = (c * β * Real.sqrt β) / 64 := by ring
    _ ≤ (Real.exp (su2NeutralDefect β L) * 64) / 64 :=
        div_le_div_of_nonneg_right h64 (by norm_num)
    _ = Real.exp (su2NeutralDefect β L) := by field_simp

/-- **HN2, AND NOT THE FLUX'S**: no constant gives the hot growth to the bracket of the flux
ratios. -/
theorem su2FluxBracket_not_hot (L : ℕ) [NeZero L] :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 1 ≤ β →
      c * β * Real.sqrt β ≤ Real.exp (su2FluxBracket β L) := by
  rintro ⟨c, hc, h⟩
  have hβ1 : (1 : ℝ) ≤ max 1 (65 / c) := le_max_left _ _
  have hβc : 65 / c ≤ max 1 (65 / c) := le_max_right _ _
  have hs : 1 ≤ Real.sqrt (max 1 (65 / c)) := Real.one_le_sqrt.mpr hβ1
  have h1 := h (max 1 (65 / c)) hβ1
  have h2 := su2FluxBracket_exp_le (max 1 (65 / c)) L
  have h3 : 65 ≤ c * max 1 (65 / c) := by
    have := (div_le_iff₀ hc).mp hβc
    linarith
  have h4 : c * max 1 (65 / c) ≤ c * max 1 (65 / c) * Real.sqrt (max 1 (65 / c)) := by
    have hcb : 0 ≤ c * max 1 (65 / c) := by positivity
    nlinarith
  linarith

end

end Aperanton.CentreFluxSU2Hot4D

#print axioms Aperanton.CentreFluxSU2Hot4D.exp_two_log_eight
#print axioms Aperanton.CentreFluxSU2Hot4D.su2FluxBracket_exp_le
#print axioms Aperanton.CentreFluxSU2Hot4D.su2NeutralDefect_hot
#print axioms Aperanton.CentreFluxSU2Hot4D.su2FluxBracket_not_hot
