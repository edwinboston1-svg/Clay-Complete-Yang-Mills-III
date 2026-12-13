/-
  Aperanton/GibbsEnergyDefectControl.lean -- A CONTROL ON THE ENERGY–DEFECT LEMMA: ON THE SPECTRUM OF ONE
  VACUUM AND `M` EQUAL EXCITED LEVELS THE DEFECT STAYS BELOW THE BAR WHILE THE THERMAL ENERGY GROWS
  LIKE `ln M`, SO NO CONSTANT BOUNDS THE ENERGY BY `A (1 + ln (1/A))`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md
  (staked before this module, commit cf8492a111); predictions D1, D2.

  The spectrum: weights `w_0 = 1` and `w_k = S / M` for `M` excited levels (`w_k = exp (-N (ε_k - ε_0))`).
  `defectA S M = 2 log (1 + S) - log (1 + S² / M)` is `log ((∑ w)² / ∑ w²)`;
  `energyU S M = S / (1 + S) · log (M / S)` is `∑ p_k log (1 / w_k)`, the thermal energy above the
  vacuum in units of the temperature.

  D1.  `weights_sum`, `weights_sq_sum`, `energy_sum`, `defectA_eq`: the closed forms are the sums.
  D2.  `energy_defect_unbounded`: for every real `C` there is `M` with `0 < A ≤ 1/75` and
       `C · A · (1 + log (1 / A)) < energyU` at `S = 1/200`.
       `defect_mul_log_le_one`: `A (1 + log (1 / A)) ≤ 1` for every `A > 0`.

  This is a control on a lemma of a pasted plan.  It proves nothing about a lattice: no transfer
  operator is in this module.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.AllCompactSimpleLieGroups

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.GibbsDefectControl

/-- The defect of the spectrum with a vacuum of weight `1` and `M` excited levels of weight `S / M`. -/
noncomputable def defectA (S : ℝ) (M : ℕ) : ℝ :=
  2 * Real.log (1 + S) - Real.log (1 + S ^ 2 / M)

/-- The thermal energy above the vacuum, in units of the temperature, of that spectrum. -/
noncomputable def energyU (S : ℝ) (M : ℕ) : ℝ :=
  S / (1 + S) * Real.log (M / S)

/-! ## D1. The closed forms are the sums -/

theorem weights_sum (S : ℝ) (M : ℕ) (hM : 0 < M) : (1 + ∑ _k : Fin M, S / M) = 1 + S := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ S hM']

theorem weights_sq_sum (S : ℝ) (M : ℕ) (hM : 0 < M) :
    (1 + ∑ _k : Fin M, (S / M) ^ 2) = 1 + S ^ 2 / M := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  field_simp

theorem energy_sum (S : ℝ) (hS : 0 < S) (M : ℕ) (hM : 0 < M) :
    ∑ _k : Fin M, S / M / (1 + S) * Real.log (1 / (S / M)) = energyU S M := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 : (M : ℝ) * (S / M / (1 + S)) = S / (1 + S) := by
    field_simp
  unfold energyU
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div_div,
    ← mul_assoc, h1]

theorem defectA_eq (S : ℝ) (hS : 0 < S) (M : ℕ) :
    Real.log ((1 + S) ^ 2 / (1 + S ^ 2 / M)) = defectA S M := by
  unfold defectA
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

/-! ## D2. No constant bounds the energy by the defect -/

/-- `A (1 + log (1 / A)) ≤ 1` for every `A > 0`. -/
theorem defect_mul_log_le_one {A : ℝ} (hA : 0 < A) : A * (1 + Real.log (1 / A)) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / A by positivity)
  have h2 : A * Real.log (1 / A) ≤ A * (1 / A - 1) := mul_le_mul_of_nonneg_left h hA.le
  have e2 : A * (1 / A - 1) = 1 - A := by
    field_simp
  calc A * (1 + Real.log (1 / A)) = A + A * Real.log (1 / A) := by ring
    _ ≤ A + (1 - A) := by linarith
    _ = 1 := by ring

/-- **THE ENERGY IS NOT BOUNDED BY THE DEFECT**: at `S = 1/200`, for every `C` some number of levels
keeps the defect in `(0, 1/75]` and puts the energy above `C · A (1 + log (1 / A))`. -/
theorem energy_defect_unbounded (C : ℝ) :
    ∃ M : ℕ, 0 < M ∧ 0 < defectA (1 / 200) M ∧ defectA (1 / 200) M ≤ 1 / 75 ∧
      C * (defectA (1 / 200) M * (1 + Real.log (1 / defectA (1 / 200) M))) <
        energyU (1 / 200) M := by
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (201 * |C|))
  have hexp : 0 < Real.exp (201 * |C|) := Real.exp_pos _
  have hMpos : (0 : ℝ) < M := lt_trans hexp hM
  have hMnat : 0 < M := by exact_mod_cast hMpos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMnat
  have h1 : Real.log (1 + 1 / 200) ≤ 1 / 200 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 200 by norm_num)
    linarith
  have hq : (0 : ℝ) ≤ (1 / 200) ^ 2 / M := by positivity
  have h2 : 0 ≤ Real.log (1 + (1 / 200) ^ 2 / M) := Real.log_nonneg (by linarith)
  have hA_le : defectA (1 / 200) M ≤ 1 / 75 := by
    unfold defectA
    linarith
  have hA_pos : 0 < defectA (1 / 200) M := by
    have e : 2 * Real.log (1 + 1 / 200) = Real.log ((1 + 1 / 200) ^ 2) := by
      rw [Real.log_pow]
      push_cast
      ring
    have hle : (1 / 200 : ℝ) ^ 2 / M ≤ (1 / 200) ^ 2 := div_le_self (by positivity) hM1
    have hsq : (1 + 1 / 200 : ℝ) ^ 2 = 1 + 1 / 100 + (1 / 200) ^ 2 := by ring
    have hlt : 1 + (1 / 200 : ℝ) ^ 2 / M < (1 + 1 / 200) ^ 2 := by
      rw [hsq]
      linarith
    unfold defectA
    rw [e]
    exact sub_pos.mpr (Real.log_lt_log (by linarith) hlt)
  have hf := defect_mul_log_le_one hA_pos
  have hone : (1 : ℝ) ≤ 1 / defectA (1 / 200) M := by
    rw [le_div_iff₀ hA_pos]
    linarith
  have hf0 : 0 ≤ defectA (1 / 200) M * (1 + Real.log (1 / defectA (1 / 200) M)) :=
    mul_nonneg hA_pos.le (by linarith [Real.log_nonneg hone])
  have hCf : C * (defectA (1 / 200) M * (1 + Real.log (1 / defectA (1 / 200) M))) ≤ |C| := by
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self C) hf0
    have h4 := mul_le_mul_of_nonneg_left hf (abs_nonneg C)
    linarith
  have hdiv : (M : ℝ) ≤ M / (1 / 200) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 200)]
    linarith
  have hL : 201 * |C| < Real.log (M / (1 / 200)) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_lt_of_le hM hdiv)
  have hu : |C| < energyU (1 / 200) M := by
    unfold energyU
    have hc : (1 / 200 : ℝ) / (1 + 1 / 200) = 1 / 201 := by norm_num
    rw [hc]
    linarith
  exact ⟨M, hMnat, hA_pos, hA_le, lt_of_le_of_lt hCf hu⟩

end Aperanton.GibbsDefectControl

#print axioms Aperanton.GibbsDefectControl.weights_sum
#print axioms Aperanton.GibbsDefectControl.weights_sq_sum
#print axioms Aperanton.GibbsDefectControl.energy_sum
#print axioms Aperanton.GibbsDefectControl.defectA_eq
#print axioms Aperanton.GibbsDefectControl.defect_mul_log_le_one
#print axioms Aperanton.GibbsDefectControl.energy_defect_unbounded
