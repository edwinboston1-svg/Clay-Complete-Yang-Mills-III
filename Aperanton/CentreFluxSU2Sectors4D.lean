/-
  Aperanton/CentreFluxSU2Sectors4D.lean -- THE CENTRE-FLUX SPLIT AT THE KERNEL'S SU(2) CARRIER.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  the section staked on 2026-11-17 at 09:52 EST (commit 5a67c60ffb; cited as section 32 by the
  correction 32.0, commit 35e89f7575), nodes SU0 to SU3.

  The carrier: `SU2Group`, `su2FundRep`, the plaquette function
  `su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq` of `Asu2` in `LastColdCoupling`
  (it is `charPlaq SU2Group su2FundRep`, `wilsonPlaq_eq_charPlaq`).

  SU0.  `su2NegOne_eq_su2DiagI_sq`: the element `-1` of `ClayYangMillsDefs` is the element
        `su2DiagI ^ 2` of `LatticeGaugeModel4D` (one object).
  SU1.  `su2FundRep_ρ_negOne`, `charPlaq_negOne_mul` (the plaquette function changes its sign
        under the twist), `charPlaq_one`, `not_blind`.
  SU2.  `SU2Twists = Fin 3 → ZMod 2` (eight elements), `su2Twist`, `su2Eta`; additive, central,
        of sign type, the signs multiplicative.
  SU3.  For `Asu2 β L`, at every `β ≥ 0` and side `L ≥ 1`: `Asu2_eq_neutral_add_flux`,
        `su2NeutralDefect_nonneg`, `su2FluxBracket_le_two_log_eight`,
        `log_one_add_su2FluxHalf_le_Asu2`, `su2FluxBracket_le_Asu2`,
        `Asu2_le_neutral_add_of_ratio_le` (`Asu2 ≤ D₀ + 14 ρ`), `su2_ratio_le_of_cold`.

  WHAT THIS IS NOT.  No ratio of sectors is shown small and the neutral defect is not bounded
  from above at any coupling above the kernel's cold range.  `(UNB)` is not proved.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CentreFluxSectorTrace4D
import Aperanton.ClayYangMillsDefs

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.CentreFluxSU2Sectors4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D

noncomputable section

/-! ## SU0 and SU1. The element `-1` and the plaquette function -/

/-- **SU0, ONE OBJECT**: the element `-1` of `ClayYangMillsDefs` is `su2DiagI ^ 2`. -/
theorem su2NegOne_eq_su2DiagI_sq :
    su2NegOne = Aperanton.LatticeGaugeModel4D.su2DiagI ^ 2 := by
  rw [su2_ext_iff, su2NegOne_val, su2DiagI_sq_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma su2NegOne_mem_center : su2NegOne ∈ Subgroup.center SU2Group :=
  (su2_mem_center_iff su2NegOne).mpr (Or.inr rfl)

lemma su2NegOne_mul_self : su2NegOne * su2NegOne = 1 := by
  rw [su2_ext_iff, su2_coe_mul, su2NegOne_val, su2_coe_one]
  simp

/-- **SU1**: the fundamental representation sends `-1` to the scalar `-1`. -/
lemma su2FundRep_ρ_negOne :
    su2FundRep.ρ su2NegOne = ((-1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  show (su2NegOne.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [su2NegOne_val]
  simp

/-- **SU1**: the plaquette function changes its sign under the twist. -/
theorem charPlaq_negOne_mul (u : SU2Group) :
    charPlaq SU2Group su2FundRep (su2NegOne * u) = - charPlaq SU2Group su2FundRep u := by
  unfold charPlaq ContUnitaryRep.char
  rw [su2FundRep.ρ_mul, su2FundRep_ρ_negOne]
  simp [Matrix.trace_neg]

lemma charPlaq_one : charPlaq SU2Group su2FundRep 1 = 2 := by
  unfold charPlaq ContUnitaryRep.char
  rw [su2FundRep.ρ_one]
  simp

/-- **SU1**: the plaquette function of SU(2) is not blind to the twist. -/
theorem not_blind :
    ¬ ∀ u : SU2Group, charPlaq SU2Group su2FundRep (su2NegOne * u) =
      charPlaq SU2Group su2FundRep u := by
  intro h
  have h1 := h 1
  rw [charPlaq_negOne_mul, charPlaq_one] at h1
  norm_num at h1

/-- The plaquette function of `Asu2` is the character of the fundamental representation. -/
theorem wilsonPlaq_eq_charPlaq :
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq = charPlaq SU2Group su2FundRep := by
  funext g
  rfl

/-! ## SU2. The eight temporal twists -/

/-- The group of the temporal centre twists of SU(2): one sign for each of the three planes
`(0, b+1)`. -/
abbrev SU2Twists : Type := Fin 3 → ZMod 2

/-- The twist of an element of `SU2Twists`: `-1` on the plane `(0, b+1)` where `a b = 1`. -/
def su2Twist (a : SU2Twists) : Fin 4 → SU2Group :=
  @Fin.cases 3 (fun _ ↦ SU2Group) 1 (fun b ↦ if a b = 1 then su2NegOne else 1)

/-- The signs of a twist. -/
def su2Eta (a : SU2Twists) (b : Fin 3) : ℝ := if a b = 1 then -1 else 1

lemma su2Twist_succ (a : SU2Twists) (b : Fin 3) :
    su2Twist a (Fin.succ b) = if a b = 1 then su2NegOne else 1 := rfl

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

/-- **K-ST5**: the twists are eight. -/
theorem card_su2Twists : Fintype.card SU2Twists = 8 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

theorem su2Twist_zero : su2Twist 0 = 1 := by
  funext ν
  refine Fin.cases ?_ (fun b ↦ ?_) ν
  · rfl
  · show (if (0 : ZMod 2) = 1 then su2NegOne else (1 : SU2Group)) = 1
    simp +decide

theorem su2Twist_add (a a' : SU2Twists) : su2Twist (a + a') = su2Twist a * su2Twist a' := by
  have key : ∀ x y : ZMod 2, (if x + y = 1 then su2NegOne else (1 : SU2Group)) =
      (if x = 1 then su2NegOne else 1) * (if y = 1 then su2NegOne else 1) := by
    intro x y
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
      simp +decide [su2NegOne_mul_self]
  funext ν
  refine Fin.cases ?_ (fun b ↦ ?_) ν
  · show (1 : SU2Group) = 1 * 1
    rw [one_mul]
  · exact key (a b) (a' b)

theorem su2Twist_mem_center (a : SU2Twists) (ν : Fin 4) :
    su2Twist a ν ∈ Subgroup.center SU2Group := by
  refine Fin.cases ?_ (fun b ↦ ?_) ν
  · exact Subgroup.one_mem _
  · rw [su2Twist_succ]
    split_ifs
    · exact su2NegOne_mem_center
    · exact Subgroup.one_mem _

theorem su2Twist_ρ (a : SU2Twists) (b : Fin 3) :
    su2FundRep.ρ (su2Twist a (Fin.succ b)) =
      ((su2Eta a b : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [su2Twist_succ]
  unfold su2Eta
  split_ifs
  · exact su2FundRep_ρ_negOne
  · rw [su2FundRep.ρ_one, Complex.ofReal_one, one_smul]

theorem su2Eta_pm (a : SU2Twists) (b : Fin 3) : su2Eta a b = 1 ∨ su2Eta a b = -1 := by
  unfold su2Eta
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem su2Eta_add (a a' : SU2Twists) (b : Fin 3) :
    su2Eta (a + a') b = su2Eta a b * su2Eta a' b := by
  have key : ∀ x y : ZMod 2, (if x + y = 1 then (-1 : ℝ) else 1) =
      (if x = 1 then (-1 : ℝ) else 1) * (if y = 1 then (-1 : ℝ) else 1) := by
    intro x y
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
      simp +decide
  exact key (a b) (a' b)

/-! ## SU3. The composed statements for the swap defect of SU(2) -/

/-- The neutral defect of SU(2): the defect of the sector of the trivial character. -/
def su2NeutralDefect (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  2 * Real.log (sector SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist 0) -
    Real.log (sector SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D L) su2Twist 0)

/-- The sum of the flux ratios of the half box. -/
def su2FluxHalf (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist

/-- The sum of the flux ratios of the full box. -/
def su2FluxFull (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D L) su2Twist

/-- The bracket of the flux ratios. -/
def su2FluxBracket (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  2 * Real.log (1 + su2FluxHalf β L) - Real.log (1 + su2FluxFull β L)

/-- **SU3**: the swap defect of SU(2) is the neutral defect plus the bracket of the flux
ratios. -/
theorem Asu2_eq_neutral_add_flux {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β L =
      su2NeutralDefect β L + su2FluxBracket β L := by
  rw [wilsonPlaq_eq_charPlaq]
  exact swapDefect4D_eq_neutral_add_flux SU2Group (continuous_charPlaq SU2Group su2FundRep) hβ L
    su2Twist su2Twist_zero

/-- **SU3**: the neutral defect of SU(2) is not negative. -/
theorem su2NeutralDefect_nonneg {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    0 ≤ su2NeutralDefect β L :=
  neutral_defect_nonneg SU2Group su2FundRep hβ L (fun a b ↦ su2Twist_mem_center a _)
    su2Twist_ρ su2Eta_pm su2Eta_add

/-- **SU3**: the bracket of the flux ratios of SU(2) is at most `2 log 8`. -/
theorem su2FluxBracket_le_two_log_eight (β : ℝ) (L : ℕ) [NeZero L] :
    su2FluxBracket β L ≤ 2 * Real.log 8 := by
  have h := flux_bracket_le_two_log_card SU2Group (continuous_charPlaq SU2Group su2FundRep)
    (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep) β L su2Twist
    su2Twist_zero su2Twist_add su2Twist_mem_center
  rw [card_su2Twists] at h
  have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  rw [h8] at h
  exact h

/-- **SU3, THE FLUX IS UNDER THE DEFECT**. -/
theorem log_one_add_su2FluxHalf_le_Asu2 {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    Real.log (1 + su2FluxHalf β L) ≤
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β L := by
  rw [wilsonPlaq_eq_charPlaq]
  exact log_one_add_fluxSum_le_swapDefect4D SU2Group su2FundRep hβ L su2Twist_zero
    (fun a b ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add

/-- **SU3**: the bracket of the flux ratios of SU(2) is at most the swap defect. -/
theorem su2FluxBracket_le_Asu2 {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    su2FluxBracket β L ≤
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β L := by
  rw [wilsonPlaq_eq_charPlaq]
  exact flux_bracket_le_swapDefect4D SU2Group su2FundRep hβ L su2Twist_zero
    (fun a b ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add

/-- **SU3, THE COMPOSED COROLLARY**: if every flux ratio of the half box is at most `ρ`, the swap
defect of SU(2) is at most the neutral defect plus `14 ρ`. -/
theorem Asu2_le_neutral_add_of_ratio_le {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {ρ : ℝ}
    (hρ : ∀ ψ : AddChar SU2Twists ℂ, ψ ≠ 0 →
      sector SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist ψ /
        sector SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist 0 ≤ ρ) :
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β L ≤
      su2NeutralDefect β L + 14 * ρ := by
  have h := flux_bracket_le_of_ratio_le SU2Group (continuous_charPlaq SU2Group su2FundRep)
    (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep) β L su2Twist
    su2Twist_zero su2Twist_add su2Twist_mem_center hρ
  rw [card_su2Twists] at h
  have h14 : 2 * (((8 : ℕ) : ℝ) - 1) * ρ = 14 * ρ := by
    push_cast
    ring
  rw [h14] at h
  rw [Asu2_eq_neutral_add_flux hβ L]
  have hb : su2FluxBracket β L ≤ 14 * ρ := h
  linarith

/-- **SU3**: in a cold box every flux ratio of the half box of SU(2) is at most
`exp (1/80) - 1`. -/
theorem su2_ratio_le_of_cold {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hcold : swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β L ≤
      1 / 80) (ψ : AddChar SU2Twists ℂ) (hψ : ψ ≠ 0) :
    sector SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist ψ /
      sector SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist 0 ≤
      Real.exp (1 / 80) - 1 := by
  rw [wilsonPlaq_eq_charPlaq] at hcold
  exact ratio_le_of_cold SU2Group su2FundRep hβ L su2Twist_zero
    (fun a b ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add hcold ψ hψ

/-- **K-ST5**: `exp (1/80) - 1 < 1/79`. -/
theorem exp_bar_sub_one_lt : Real.exp (1 / 80) - 1 < 1 / 79 := by
  have h := Real.exp_bound' (x := (1 : ℝ) / 80) (by norm_num) (by norm_num) (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

end

end Aperanton.CentreFluxSU2Sectors4D

#print axioms Aperanton.CentreFluxSU2Sectors4D.su2NegOne_eq_su2DiagI_sq
#print axioms Aperanton.CentreFluxSU2Sectors4D.not_blind
#print axioms Aperanton.CentreFluxSU2Sectors4D.card_su2Twists
#print axioms Aperanton.CentreFluxSU2Sectors4D.Asu2_eq_neutral_add_flux
#print axioms Aperanton.CentreFluxSU2Sectors4D.su2NeutralDefect_nonneg
#print axioms Aperanton.CentreFluxSU2Sectors4D.su2FluxBracket_le_two_log_eight
#print axioms Aperanton.CentreFluxSU2Sectors4D.log_one_add_su2FluxHalf_le_Asu2
#print axioms Aperanton.CentreFluxSU2Sectors4D.su2FluxBracket_le_Asu2
#print axioms Aperanton.CentreFluxSU2Sectors4D.Asu2_le_neutral_add_of_ratio_le
#print axioms Aperanton.CentreFluxSU2Sectors4D.su2_ratio_le_of_cold
#print axioms Aperanton.CentreFluxSU2Sectors4D.exp_bar_sub_one_lt
