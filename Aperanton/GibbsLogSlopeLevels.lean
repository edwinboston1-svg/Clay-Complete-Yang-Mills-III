/-
  Aperanton/GibbsLogSlopeLevels.lean -- THE LOGARITHMIC SLOPE FROM THE LEVELS: THE HALF-TIME JENSEN
  INEQUALITY WITH NO COUNT OF THE LEVELS, THE RIGHT SIDE OF (LS) FROM A HALF-TIME BOUND, AND THE
  SLOPE OF THE DEFECT OF A SPECTRUM WHOSE GAPS MOVE IN PROPORTION TO THEMSELVES.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 14 (staked before this module, commit 31ba4680bc); predictions D18 to D21.

  For excited weights `0 < w_i ≤ 1`: `S = ∑ w_i`, `H = ∑ √w_i` (the same sum at half the time),
  `Q = ∑ w_i²` (at twice the time), `W = ∑ w_i log (1/w_i)`, defect `A = log ((1+S)²/(1+Q))`.

  D18.  `halfTime_jensen`: `W ≤ 2 S log (H/S)`.
  D19.  `halfSum_sq_le` (`H² ≤ M S`), `halfTime_le_count` (`2 S log (H/S) ≤ S log (M/S)`),
        `halfSum_sq_eq_of_const` (equality for `M` equal weights: there `K² = M`).
  D20.  `defect_le_two_mul_sum`, `two_mul_sum_le_of_defect` (`A/2 ≤ S`, `2 S (1 - A)² ≤ A`),
        `levels_logSlope_static`: with `H ≤ K √S`, `K ≥ 1`, `A ≤ a' < 1`:
        `2 W ≤ (1 + log (2K²)/log (1/a'))/(1 - a')² · A log (1/A)`.
  D21.  `levelDefect`, `levelDefect_eq_static`, `levelDefect_deriv_le` (`A' ≤ 2 c₁ W` when no gap
        rises and none falls faster than `c₁` times itself), `levelDefect_logSlope` (the bound
        `A' ≤ c₁ c_K A log (1/A)` of (LS)).
  D23.  (section 18 of the page, staked 0030ec1733) `logSlope_of_aggregate`: for two functions
        `S`, `Q` of the coupling with `S' ≤ c₁ W`, `Q' ≥ 0` and a static bound
        `2 W ≤ C · A log (1/A)`: `A' ≤ c₁ C · A log (1/A)`.  No level is differentiated.
  D24.  (the same section) `levels_logSlope_static_holder`: with `(∑ √w)² ≤ C (∑ w)^(1-θ)` and a
        defect of at most `a' ≤ 1/2`:
        `2 W ≤ (1 + θ + log (2^(1+θ) C)/log (1/a'))/(1 - a')² · A log (1/A)`.
        A bounded `K` is more than D20 needs: `K²` may grow like a power of `1/S`.

  The technique is classical: Jensen's inequality for the logarithm with the weights as the
  measure, Cauchy–Schwarz, the derivative of a finite sum (`W = 0`).  It composes
  `SwapDefectSpine.sum_sq_le_sq_sum` (`∑ w² ≤ (∑ w)²`), which the tree already held.

  WHAT THIS IS NOT.  A statement about any lattice.  The two hypotheses of D21 -- the running of
  the gaps and the half-time bound `H ≤ K √S` (reverse doubling) -- are open for the transfer
  operator of every slice.  No transfer operator and no lattice is in this module.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.GibbsEnergyDefectBound
import Aperanton.SwapDefectSpine

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Set

namespace Aperanton.GibbsDefectControl

variable {ι : Type*} [Fintype ι]

/-! ## D18. The half-time Jensen inequality -/

/-- **THE HALF-TIME JENSEN, NO COUNT OF THE LEVELS**: `∑ w log (1/w) ≤ 2 S log (H/S)`. -/
theorem halfTime_jensen [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∑ i, w i * Real.log (1 / w i) ≤
      2 * (∑ i, w i) * Real.log ((∑ i, Real.sqrt (w i)) / ∑ i, w i) := by
  have hS : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
    (w := fun i : ι ↦ w i / ∑ j, w j) (p := fun i : ι ↦ 1 / Real.sqrt (w i))
    (fun i _ ↦ (div_pos (hw i) hS).le)
    (by rw [← Finset.sum_div, div_self hS.ne'])
    (fun i _ ↦ Set.mem_Ioi.mpr (one_div_pos.mpr (Real.sqrt_pos.mpr (hw i))))
  simp only [smul_eq_mul] at hJ
  have hterm : ∀ i, w i / (∑ j, w j) * Real.log (1 / Real.sqrt (w i)) =
      1 / (2 * ∑ j, w j) * (w i * Real.log (1 / w i)) := by
    intro i
    have e1 : Real.log (1 / Real.sqrt (w i)) = -(Real.log (w i) / 2) := by
      rw [one_div, Real.log_inv, Real.log_sqrt (hw i).le]
    have e2 : Real.log (1 / w i) = -Real.log (w i) := by
      rw [one_div, Real.log_inv]
    rw [e1, e2]
    ring
  have hpt : ∀ i, w i / (∑ j, w j) * (1 / Real.sqrt (w i)) = Real.sqrt (w i) / ∑ j, w j := by
    intro i
    have hs : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i)
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i).le
    rw [div_mul_div_comm, mul_one, div_eq_div_iff (mul_pos hS hs).ne' hS.ne']
    calc w i * (∑ j, w j) = (Real.sqrt (w i) * Real.sqrt (w i)) * (∑ j, w j) := by rw [hsq]
      _ = Real.sqrt (w i) * ((∑ j, w j) * Real.sqrt (w i)) := by ring
  have h1 : ∑ i, w i / (∑ j, w j) * Real.log (1 / Real.sqrt (w i)) =
      1 / (2 * ∑ j, w j) * ∑ i, w i * Real.log (1 / w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have h2 : ∑ i, w i / (∑ j, w j) * (1 / Real.sqrt (w i)) =
      (∑ i, Real.sqrt (w i)) / ∑ j, w j := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ hpt i
  rw [h1, h2] at hJ
  have h3 := mul_le_mul_of_nonneg_left hJ (mul_pos two_pos hS).le
  have e : 2 * (∑ i, w i) * (1 / (2 * ∑ j, w j) * ∑ i, w i * Real.log (1 / w i)) =
      ∑ i, w i * Real.log (1 / w i) := by
    rw [← mul_assoc, mul_one_div_cancel (mul_pos two_pos hS).ne', one_mul]
  rwa [e] at h3

/-! ## D19. The count of the levels is the worst case of the half-time sum -/

/-- Cauchy–Schwarz: `H² ≤ M S`. -/
theorem halfSum_sq_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, Real.sqrt (w i)) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, w i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
    (fun i ↦ Real.sqrt (w i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have e : ∑ i, Real.sqrt (w i) ^ 2 = ∑ i, w i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hw i)
  rwa [e] at h

/-- For `M` equal weights the half-time sum attains the count: `H² = M S`. -/
theorem halfSum_sq_eq_of_const {v : ℝ} (hv : 0 ≤ v) :
    (∑ _i : ι, Real.sqrt v) ^ 2 = (Fintype.card ι : ℝ) * ∑ _i : ι, v := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_pow, Real.sq_sqrt hv]
  ring

/-- **D18 GIVES D4 AND NEVER MORE**: `2 S log (H/S) ≤ S log (M/S)`. -/
theorem halfTime_le_count [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    2 * (∑ i, w i) * Real.log ((∑ i, Real.sqrt (w i)) / ∑ i, w i) ≤
      (∑ i, w i) * Real.log ((Fintype.card ι : ℝ) / ∑ i, w i) := by
  have hS : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hH : 0 < ∑ i, Real.sqrt (w i) :=
    Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.mpr (hw i)) Finset.univ_nonempty
  have hq : 0 < (∑ i, Real.sqrt (w i)) / ∑ i, w i := div_pos hH hS
  have hCS := halfSum_sq_le w fun i ↦ (hw i).le
  have h2 : ((∑ i, Real.sqrt (w i)) / ∑ i, w i) ^ 2 ≤ (Fintype.card ι : ℝ) / ∑ i, w i := by
    rw [le_div_iff₀ hS, div_pow]
    have e : (∑ i, Real.sqrt (w i)) ^ 2 / (∑ i, w i) ^ 2 * ∑ i, w i =
        (∑ i, Real.sqrt (w i)) ^ 2 / ∑ i, w i := by
      rw [sq (∑ i, w i), div_mul_eq_mul_div, mul_div_mul_right _ _ hS.ne']
    rw [e, div_le_iff₀ hS]
    exact hCS
  have hpow : Real.log (((∑ i, Real.sqrt (w i)) / ∑ i, w i) ^ 2) =
      2 * Real.log ((∑ i, Real.sqrt (w i)) / ∑ i, w i) := by
    rw [Real.log_pow]
    norm_num
  have h3 : 2 * Real.log ((∑ i, Real.sqrt (w i)) / ∑ i, w i) ≤
      Real.log ((Fintype.card ι : ℝ) / ∑ i, w i) := by
    rw [← hpow]
    exact Real.log_le_log (pow_pos hq 2) h2
  calc 2 * (∑ i, w i) * Real.log ((∑ i, Real.sqrt (w i)) / ∑ i, w i)
      = (∑ i, w i) * (2 * Real.log ((∑ i, Real.sqrt (w i)) / ∑ i, w i)) := by ring
    _ ≤ (∑ i, w i) * Real.log ((Fintype.card ι : ℝ) / ∑ i, w i) :=
        mul_le_mul_of_nonneg_left h3 hS.le

/-! ## D20. The defect against the sum, and the right side of (LS) -/

/-- The defect is at most twice the sum: `A ≤ 2 S`. -/
theorem defect_le_two_mul_sum (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)) ≤ 2 * ∑ i, w i := by
  have hS0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ ↦ (hw i).le
  have hQ0 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hpos : 0 < (1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2) := by positivity
  have h1 : (1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2) ≤ (1 + ∑ i, w i) ^ 2 :=
    div_le_self (sq_nonneg _) (by linarith)
  have h2 : Real.log ((1 + ∑ i, w i) ^ 2) = 2 * Real.log (1 + ∑ i, w i) := by
    rw [Real.log_pow]
    norm_num
  have h3 : Real.log (1 + ∑ i, w i) ≤ ∑ i, w i := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ∑ i, w i)
    linarith
  calc Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2))
      ≤ Real.log ((1 + ∑ i, w i) ^ 2) := Real.log_le_log hpos h1
    _ = 2 * Real.log (1 + ∑ i, w i) := h2
    _ ≤ 2 * ∑ i, w i := by linarith

/-- The sum is at most the defect over `2 (1 - A)²`: `2 S (1 - A)² ≤ A` when `A < 1`. -/
theorem two_mul_sum_le_of_defect (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∀ i, w i ≤ 1)
    (hA1 : Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)) < 1) :
    2 * (∑ i, w i) * (1 - Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2))) ^ 2 ≤
      Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)) := by
  set S : ℝ := ∑ i, w i with hSdef
  set Q : ℝ := ∑ i, w i ^ 2 with hQdef
  set A : ℝ := Real.log ((1 + S) ^ 2 / (1 + Q)) with hAdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (hw i).le
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hQS2 : Q ≤ S ^ 2 := SwapDefectSpine.sum_sq_le_sq_sum Finset.univ w fun i _ ↦ (hw i).le
  have hQS : Q ≤ S := Finset.sum_le_sum fun i _ ↦ by
    have h1 := hw i
    have h2 := hw1 i
    nlinarith
  have hx : 0 < (1 + S) ^ 2 / (1 + Q) := by positivity
  -- A ≥ 1 - x⁻¹ with x⁻¹ = (1 + Q)/(1 + S)²
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hinv : ((1 + S) ^ 2 / (1 + Q))⁻¹ = (1 + Q) / (1 + S) ^ 2 := inv_div _ _
  rw [hinv] at hlog
  have h1S : 0 < 1 + S := by linarith
  have h1S2 : 0 < (1 + S) ^ 2 := by positivity
  -- (3a) S ≤ A (1 + S)
  have ha : S ≤ A * (1 + S) := by
    have hq1 : (1 + Q) / (1 + S) ^ 2 ≤ (1 + S) / (1 + S) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) h1S2.le
    have e : (1 + S) / (1 + S) ^ 2 = 1 / (1 + S) := by
      rw [sq, div_mul_eq_div_div, div_self h1S.ne']
    rw [e] at hq1
    have hA_ge : 1 - 1 / (1 + S) ≤ A := by linarith
    have e2 : (1 - 1 / (1 + S)) * (1 + S) = S := by
      field_simp
      ring
    have := mul_le_mul_of_nonneg_right hA_ge h1S.le
    linarith
  -- (3b) 2 S ≤ A (1 + S)²
  have hb : 2 * S ≤ A * (1 + S) ^ 2 := by
    have hq2 : (1 + Q) / (1 + S) ^ 2 ≤ (1 + S ^ 2) / (1 + S) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) h1S2.le
    have hA_ge : 1 - (1 + S ^ 2) / (1 + S) ^ 2 ≤ A := by linarith
    have e2 : (1 - (1 + S ^ 2) / (1 + S) ^ 2) * (1 + S) ^ 2 = 2 * S := by
      field_simp
      ring
    have := mul_le_mul_of_nonneg_right hA_ge h1S2.le
    linarith
  -- (3c) (1 + S)(1 - A) ≤ 1
  have h1A : 0 < 1 - A := by linarith
  have hc : (1 + S) * (1 - A) ≤ 1 := by nlinarith
  have hc0 : 0 ≤ (1 + S) * (1 - A) := by positivity
  have hc2 : ((1 + S) * (1 - A)) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hc0 hc 2
    simpa using this
  have hA0 : 0 ≤ A := by
    have : 0 ≤ A * (1 + S) ^ 2 := le_trans (by positivity) hb
    by_contra hneg
    have hneg' : A < 0 := not_le.mp hneg
    nlinarith
  calc 2 * S * (1 - A) ^ 2 ≤ A * (1 + S) ^ 2 * (1 - A) ^ 2 :=
        mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = A * ((1 + S) * (1 - A)) ^ 2 := by ring
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left hc2 hA0
    _ = A := mul_one A

/-- **D20, THE RIGHT SIDE OF (LS) FROM A HALF-TIME BOUND.**  With `H ≤ K √S`, `K ≥ 1` and a defect
`A ≤ a' < 1`: `2 W ≤ (1 + log (2K²)/log (1/a'))/(1 - a')² · A log (1/A)`. -/
theorem levels_logSlope_static [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hw1 : ∀ i, w i ≤ 1) {K a' : ℝ} (hK : 1 ≤ K) (ha' : a' < 1)
    (hH : ∑ i, Real.sqrt (w i) ≤ K * Real.sqrt (∑ i, w i))
    (hA : Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)) ≤ a') :
    2 * ∑ i, w i * Real.log (1 / w i) ≤
      (1 + Real.log (2 * K ^ 2) / Real.log (1 / a')) / (1 - a') ^ 2 *
        (Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)) *
          Real.log (1 / Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)))) := by
  have hJ := halfTime_jensen w hw
  have hA2 := defect_le_two_mul_sum w hw
  have hSA := two_mul_sum_le_of_defect w hw hw1 (lt_of_le_of_lt hA ha')
  set S : ℝ := ∑ i, w i with hSdef
  set Q : ℝ := ∑ i, w i ^ 2 with hQdef
  set A : ℝ := Real.log ((1 + S) ^ 2 / (1 + Q)) with hAdef
  set Hh : ℝ := ∑ i, Real.sqrt (w i) with hHdef
  set W : ℝ := ∑ i, w i * Real.log (1 / w i) with hWdef
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hHpos : 0 < Hh := Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.mpr (hw i)) Finset.univ_nonempty
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hsS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  -- the defect is positive
  have hQS2 : Q ≤ S ^ 2 := SwapDefectSpine.sum_sq_le_sq_sum Finset.univ w fun i _ ↦ (hw i).le
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hApos : 0 < A := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + Q)]
    nlinarith
  have ha'pos : 0 < a' := lt_of_lt_of_le hApos hA
  have h1a : 0 < 1 - a' := by linarith
  have h1A : 0 < 1 - A := by linarith
  -- (4) W ≤ S log (K²/S)
  have hW1 : W ≤ S * Real.log (K ^ 2 / S) := by
    have hq : Hh / S ≤ K * Real.sqrt S / S := div_le_div_of_nonneg_right hH hS.le
    have hlog1 : Real.log (Hh / S) ≤ Real.log (K * Real.sqrt S / S) :=
      Real.log_le_log (div_pos hHpos hS) hq
    have hsq : (K * Real.sqrt S / S) ^ 2 = K ^ 2 / S := by
      rw [div_pow, mul_pow, Real.sq_sqrt hS.le, sq S, mul_div_mul_right _ _ hS.ne']
    have hpow : Real.log ((K * Real.sqrt S / S) ^ 2) = 2 * Real.log (K * Real.sqrt S / S) := by
      rw [Real.log_pow]
      norm_num
    rw [hsq] at hpow
    calc W ≤ 2 * S * Real.log (Hh / S) := hJ
      _ ≤ 2 * S * Real.log (K * Real.sqrt S / S) :=
          mul_le_mul_of_nonneg_left hlog1 (mul_pos two_pos hS).le
      _ = S * Real.log (K ^ 2 / S) := by rw [hpow]; ring
  -- (5) log (K²/S) ≤ log (2K²/A)
  have hK2 : 0 < K ^ 2 := by positivity
  have hlog2 : Real.log (K ^ 2 / S) ≤ Real.log (2 * K ^ 2 / A) := by
    refine Real.log_le_log (div_pos hK2 hS) ?_
    rw [div_le_div_iff₀ hS hApos]
    nlinarith
  have hL2 : 0 ≤ Real.log (2 * K ^ 2 / A) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hApos]
    nlinarith
  -- (7) log (2K²/A) = log (2K²) + log (1/A) ≤ (1 + ρ) log (1/A)
  have h2K : 1 ≤ 2 * K ^ 2 := by nlinarith
  have hl2K : 0 ≤ Real.log (2 * K ^ 2) := Real.log_nonneg h2K
  have hLA : Real.log (1 / a') ≤ Real.log (1 / A) :=
    Real.log_le_log (one_div_pos.mpr ha'pos) (one_div_le_one_div_of_le hApos hA)
  have hLa : 0 < Real.log (1 / a') := Real.log_pos (one_lt_one_div ha'pos ha')
  have hsplit : Real.log (2 * K ^ 2 / A) = Real.log (2 * K ^ 2) + Real.log (1 / A) := by
    rw [Real.log_div (by positivity) hApos.ne', one_div, Real.log_inv]
    ring
  have hrho : Real.log (2 * K ^ 2) ≤
      Real.log (2 * K ^ 2) / Real.log (1 / a') * Real.log (1 / A) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLa]
    exact mul_le_mul_of_nonneg_left hLA hl2K
  have hL2le : Real.log (2 * K ^ 2 / A) ≤
      (1 + Real.log (2 * K ^ 2) / Real.log (1 / a')) * Real.log (1 / A) := by
    rw [hsplit]
    linarith
  -- (6) 2 W ≤ 2 S log (2K²/A), and 2 S (1 - A)² ≤ A
  have hW2 : 2 * W ≤ 2 * S * Real.log (2 * K ^ 2 / A) := by
    have := mul_le_mul_of_nonneg_left hlog2 hS.le
    linarith
  have hLApos : 0 < Real.log (1 / A) := lt_of_lt_of_le hLa hLA
  have hrhoc : 0 ≤ 1 + Real.log (2 * K ^ 2) / Real.log (1 / a') := by
    have : 0 ≤ Real.log (2 * K ^ 2) / Real.log (1 / a') := div_nonneg hl2K hLa.le
    linarith
  -- 2 S ≤ A / (1 - A)² ≤ A / (1 - a')²
  have h2S : 2 * S ≤ A / (1 - a') ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hmono : (1 - a') ^ 2 ≤ (1 - A) ^ 2 := pow_le_pow_left₀ h1a.le (by linarith) 2
    calc 2 * S * (1 - a') ^ 2 ≤ 2 * S * (1 - A) ^ 2 :=
          mul_le_mul_of_nonneg_left hmono (mul_pos two_pos hS).le
      _ ≤ A := hSA
  calc 2 * W ≤ 2 * S * Real.log (2 * K ^ 2 / A) := hW2
    _ ≤ A / (1 - a') ^ 2 * Real.log (2 * K ^ 2 / A) := mul_le_mul_of_nonneg_right h2S hL2
    _ ≤ A / (1 - a') ^ 2 *
          ((1 + Real.log (2 * K ^ 2) / Real.log (1 / a')) * Real.log (1 / A)) :=
        mul_le_mul_of_nonneg_left hL2le (div_nonneg hApos.le (sq_nonneg _))
    _ = (1 + Real.log (2 * K ^ 2) / Real.log (1 / a')) / (1 - a') ^ 2 *
          (A * Real.log (1 / A)) := by ring

/-! ## D21. The slope of the defect of a spectrum -/

/-- The defect at the time `N` of a spectrum of gaps `g i β`: `2 log (1 + S) - log (1 + Q)`,
`S = ∑ e^{-N g}`, `Q = ∑ (e^{-N g})²`. -/
noncomputable def levelDefect (g : ι → ℝ → ℝ) (N β : ℝ) : ℝ :=
  2 * Real.log (1 + ∑ i, Real.exp (-N * g i β)) -
    Real.log (1 + ∑ i, Real.exp (-N * g i β) ^ 2)

/-- It is the defect `log ((1+S)²/(1+Q))` of the weights `e^{-N g}`. -/
theorem levelDefect_eq_static (g : ι → ℝ → ℝ) (N β : ℝ) :
    levelDefect g N β =
      Real.log ((1 + ∑ i, Real.exp (-N * g i β)) ^ 2 /
        (1 + ∑ i, Real.exp (-N * g i β) ^ 2)) := by
  have hS0 : 0 ≤ ∑ i, Real.exp (-N * g i β) := Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hQ0 : 0 ≤ ∑ i, Real.exp (-N * g i β) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  unfold levelDefect
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  norm_num

/-- **D21, THE SLOPE IN LEVEL FORM.**  If no gap rises with the coupling and none falls faster
than `c₁` times itself, the defect of the spectrum is differentiable and its slope is at most
`2 c₁ ∑ w log (1/w)`, `w = e^{-N g}`. -/
theorem levelDefect_deriv_le (g g' : ι → ℝ → ℝ) {N β c₁ : ℝ} (hN : 0 < N) (hc₁ : 0 ≤ c₁)
    (hg : ∀ i, HasDerivAt (g i) (g' i β) β)
    (hrun : ∀ i, -(c₁ * g i β) ≤ g' i β ∧ g' i β ≤ 0) :
    ∃ A' : ℝ, HasDerivAt (fun b ↦ levelDefect g N b) A' β ∧
      A' ≤ 2 * c₁ * ∑ i, Real.exp (-N * g i β) * Real.log (1 / Real.exp (-N * g i β)) := by
  have hw : ∀ i, HasDerivAt (fun b ↦ Real.exp (-N * g i b))
      (Real.exp (-N * g i β) * (-N * g' i β)) β := fun i ↦ ((hg i).const_mul (-N)).exp
  have hw2 : ∀ i, HasDerivAt (fun b ↦ Real.exp (-N * g i b) ^ 2)
      (2 * Real.exp (-N * g i β) * (Real.exp (-N * g i β) * (-N * g' i β))) β := fun i ↦ by
    have h := (hw i).fun_pow 2
    simpa using h
  have hs : HasDerivAt (fun b ↦ ∑ i, Real.exp (-N * g i b))
      (∑ i, Real.exp (-N * g i β) * (-N * g' i β)) β :=
    HasDerivAt.fun_sum fun i _ ↦ hw i
  have hq : HasDerivAt (fun b ↦ ∑ i, Real.exp (-N * g i b) ^ 2)
      (∑ i, 2 * Real.exp (-N * g i β) * (Real.exp (-N * g i β) * (-N * g' i β))) β :=
    HasDerivAt.fun_sum fun i _ ↦ hw2 i
  have hS0 : 0 ≤ ∑ i, Real.exp (-N * g i β) := Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hQ0 : 0 ≤ ∑ i, Real.exp (-N * g i β) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h1 := ((hs.const_add 1).log (by linarith)).const_mul 2
  have h2 := (hq.const_add 1).log (by linarith)
  refine ⟨_, h1.sub h2, ?_⟩
  -- the first term is at most 2 c₁ W, the second is nonpositive
  have hsterm : ∀ i, Real.exp (-N * g i β) * (-N * g' i β) ≤
      c₁ * (Real.exp (-N * g i β) * Real.log (1 / Real.exp (-N * g i β))) := by
    intro i
    have hlog : Real.log (1 / Real.exp (-N * g i β)) = N * g i β := by
      rw [one_div, Real.log_inv, Real.log_exp]
      ring
    rw [hlog]
    have hpos := Real.exp_pos (-N * g i β)
    have h1' : -N * g' i β ≤ c₁ * (N * g i β) := by nlinarith [(hrun i).1]
    calc Real.exp (-N * g i β) * (-N * g' i β) ≤ Real.exp (-N * g i β) * (c₁ * (N * g i β)) :=
          mul_le_mul_of_nonneg_left h1' hpos.le
      _ = c₁ * (Real.exp (-N * g i β) * (N * g i β)) := by ring
  have hsnn : 0 ≤ ∑ i, Real.exp (-N * g i β) * (-N * g' i β) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le (by nlinarith [(hrun i).2])
  have hqnn : 0 ≤ ∑ i, 2 * Real.exp (-N * g i β) * (Real.exp (-N * g i β) * (-N * g' i β)) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (by nlinarith [(hrun i).2]))
  have hsle : ∑ i, Real.exp (-N * g i β) * (-N * g' i β) ≤
      c₁ * ∑ i, Real.exp (-N * g i β) * Real.log (1 / Real.exp (-N * g i β)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hsterm i
  have hWnn : 0 ≤ ∑ i, Real.exp (-N * g i β) * (-N * g' i β) := hsnn
  have hdiv1 : (∑ i, Real.exp (-N * g i β) * (-N * g' i β)) /
      (1 + ∑ i, Real.exp (-N * g i β)) ≤ ∑ i, Real.exp (-N * g i β) * (-N * g' i β) :=
    div_le_self hsnn (by linarith)
  have hdiv2 : 0 ≤ (∑ i, 2 * Real.exp (-N * g i β) * (Real.exp (-N * g i β) * (-N * g' i β))) /
      (1 + ∑ i, Real.exp (-N * g i β) ^ 2) := div_nonneg hqnn (by linarith)
  linarith

/-- **D21, (LS) FROM THE LEVELS.**  With the running of the gaps (`-c₁ g ≤ g' ≤ 0`), the half-time
bound `H ≤ K √S` and a defect at most `a' < 1`, the slope of the defect is at most
`c₁ · (1 + log (2K²)/log (1/a'))/(1 - a')² · A log (1/A)`. -/
theorem levelDefect_logSlope [Nonempty ι] (g g' : ι → ℝ → ℝ) {N β c₁ K a' : ℝ} (hN : 0 < N)
    (hc₁ : 0 ≤ c₁) (hg : ∀ i, HasDerivAt (g i) (g' i β) β) (hpos : ∀ i, 0 < g i β)
    (hrun : ∀ i, -(c₁ * g i β) ≤ g' i β ∧ g' i β ≤ 0) (hK : 1 ≤ K) (ha' : a' < 1)
    (hH : ∑ i, Real.sqrt (Real.exp (-N * g i β)) ≤
      K * Real.sqrt (∑ i, Real.exp (-N * g i β)))
    (hA : levelDefect g N β ≤ a') :
    ∃ A' : ℝ, HasDerivAt (fun b ↦ levelDefect g N b) A' β ∧
      A' ≤ c₁ * ((1 + Real.log (2 * K ^ 2) / Real.log (1 / a')) / (1 - a') ^ 2) *
        (levelDefect g N β * Real.log (1 / levelDefect g N β)) := by
  obtain ⟨A', hA', hle⟩ := levelDefect_deriv_le g g' hN hc₁ hg hrun
  refine ⟨A', hA', ?_⟩
  have hw : ∀ i, 0 < Real.exp (-N * g i β) := fun i ↦ Real.exp_pos _
  have hw1 : ∀ i, Real.exp (-N * g i β) ≤ 1 := fun i ↦ by
    rw [Real.exp_le_one_iff]
    nlinarith [hpos i]
  rw [levelDefect_eq_static] at hA ⊢
  have hstat := levels_logSlope_static (fun i ↦ Real.exp (-N * g i β)) hw hw1 hK ha' hH hA
  have h := mul_le_mul_of_nonneg_left hstat hc₁
  calc A' ≤ 2 * c₁ * ∑ i, Real.exp (-N * g i β) * Real.log (1 / Real.exp (-N * g i β)) := hle
    _ = c₁ * (2 * ∑ i, Real.exp (-N * g i β) * Real.log (1 / Real.exp (-N * g i β))) := by ring
    _ ≤ c₁ * ((1 + Real.log (2 * K ^ 2) / Real.log (1 / a')) / (1 - a') ^ 2 *
          (Real.log ((1 + ∑ i, Real.exp (-N * g i β)) ^ 2 /
              (1 + ∑ i, Real.exp (-N * g i β) ^ 2)) *
            Real.log (1 / Real.log ((1 + ∑ i, Real.exp (-N * g i β)) ^ 2 /
              (1 + ∑ i, Real.exp (-N * g i β) ^ 2))))) := h
    _ = c₁ * ((1 + Real.log (2 * K ^ 2) / Real.log (1 / a')) / (1 - a') ^ 2) *
          (Real.log ((1 + ∑ i, Real.exp (-N * g i β)) ^ 2 /
              (1 + ∑ i, Real.exp (-N * g i β) ^ 2)) *
            Real.log (1 / Real.log ((1 + ∑ i, Real.exp (-N * g i β)) ^ 2 /
              (1 + ∑ i, Real.exp (-N * g i β) ^ 2)))) := by ring

/-! ## D23. The aggregate form: two inequalities on two traces -/

/-- **D23, THE AGGREGATE FORM OF D21.**  `S` and `Q` are the two sums as functions of the coupling
(for a transfer operator: the excited parts of the traces at the time `N` and at the time `2N`).  If
`S' ≤ c₁ W`, `Q' ≥ 0`, and the static bound `2 W ≤ C · A log (1/A)` holds for the defect
`A = 2 log (1 + S) - log (1 + Q)`, then `A' ≤ c₁ C · A log (1/A)`.  No level is differentiated: an
instance supplies two inequalities on two traces and one static bound. -/
theorem logSlope_of_aggregate {S Q : ℝ → ℝ} {S' Q' W C c₁ β : ℝ}
    (hS : HasDerivAt S S' β) (hQ : HasDerivAt Q Q' β)
    (hS0 : 0 ≤ S β) (hQ0 : 0 ≤ Q β) (hQ' : 0 ≤ Q') (hc₁ : 0 ≤ c₁) (hW : 0 ≤ W)
    (hrun : S' ≤ c₁ * W)
    (hstatic : 2 * W ≤ C * ((2 * Real.log (1 + S β) - Real.log (1 + Q β)) *
      Real.log (1 / (2 * Real.log (1 + S β) - Real.log (1 + Q β))))) :
    ∃ A' : ℝ, HasDerivAt (fun b ↦ 2 * Real.log (1 + S b) - Real.log (1 + Q b)) A' β ∧
      A' ≤ c₁ * C * ((2 * Real.log (1 + S β) - Real.log (1 + Q β)) *
        Real.log (1 / (2 * Real.log (1 + S β) - Real.log (1 + Q β)))) := by
  have h1S : 0 < 1 + S β := by linarith
  have h1Q : 0 < 1 + Q β := by linarith
  have hd1 : HasDerivAt (fun b ↦ 2 * Real.log (1 + S b)) (2 * (S' / (1 + S β))) β :=
    ((hS.const_add 1).log h1S.ne').const_mul 2
  have hd2 : HasDerivAt (fun b ↦ Real.log (1 + Q b)) (Q' / (1 + Q β)) β :=
    (hQ.const_add 1).log h1Q.ne'
  refine ⟨2 * (S' / (1 + S β)) - Q' / (1 + Q β), hd1.sub hd2, ?_⟩
  have hq : 0 ≤ Q' / (1 + Q β) := div_nonneg hQ' h1Q.le
  have hcW : 0 ≤ c₁ * W := mul_nonneg hc₁ hW
  have hs : S' / (1 + S β) ≤ c₁ * W := by
    rcases le_or_gt 0 S' with h | h
    · calc S' / (1 + S β) ≤ S' / 1 := div_le_div_of_nonneg_left h one_pos (by linarith)
        _ = S' := div_one S'
        _ ≤ c₁ * W := hrun
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg h.le h1S.le) hcW
  have hmul := mul_le_mul_of_nonneg_left hstatic hc₁
  calc 2 * (S' / (1 + S β)) - Q' / (1 + Q β) ≤ 2 * (c₁ * W) := by linarith
    _ = c₁ * (2 * W) := by ring
    _ ≤ c₁ * (C * ((2 * Real.log (1 + S β) - Real.log (1 + Q β)) *
          Real.log (1 / (2 * Real.log (1 + S β) - Real.log (1 + Q β))))) := hmul
    _ = c₁ * C * ((2 * Real.log (1 + S β) - Real.log (1 + Q β)) *
          Real.log (1 / (2 * Real.log (1 + S β) - Real.log (1 + Q β)))) := by ring

/-! ## D24. The Hölder form of the half-time hypothesis -/

/-- **D24, THE HÖLDER FORM.**  The half-time hypothesis of D20 enters its constant only as
`log (2K²)/log (1/A)`, so `K²` may grow like a power of `1/S`: if `(∑ √w)² ≤ C (∑ w)^(1-θ)` with
`C ≥ 1`, `θ ≥ 0`, and the defect is at most `a' ≤ 1/2`, then
`2 ∑ w log (1/w) ≤ (1 + θ + log (2^(1+θ) C)/log (1/a'))/(1 - a')² · A log (1/A)`:
one constant for the whole cold region under the bar, whatever the depth. -/
theorem levels_logSlope_static_holder [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hw1 : ∀ i, w i ≤ 1) {C θ a' : ℝ} (hC : 1 ≤ C) (hθ : 0 ≤ θ) (ha'0 : 0 < a')
    (ha' : a' ≤ 1 / 2)
    (hH : (∑ i, Real.sqrt (w i)) ^ 2 ≤ C * (∑ i, w i) ^ (1 - θ))
    (hA : Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)) ≤ a') :
    2 * ∑ i, w i * Real.log (1 / w i) ≤
      (1 + θ + Real.log (2 ^ (1 + θ) * C) / Real.log (1 / a')) / (1 - a') ^ 2 *
        (Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)) *
          Real.log (1 / Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)))) := by
  have hA2 := defect_le_two_mul_sum w hw
  have hA1 : Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)) < 1 := by linarith
  have hSA := two_mul_sum_le_of_defect w hw hw1 hA1
  have hSpos : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  set S : ℝ := ∑ i, w i with hSdef
  set A : ℝ := Real.log ((1 + S) ^ 2 / (1 + ∑ i, w i ^ 2)) with hAdef
  have h1A : 0 < 1 - A := by linarith
  have hApos : 0 < A := by
    have h : 0 < 2 * S * (1 - A) ^ 2 := by positivity
    linarith
  have hS1 : S ≤ 1 := by
    have h14 : (1 : ℝ) / 4 ≤ (1 - A) ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_left h14 (by positivity : (0 : ℝ) ≤ 2 * S)
    linarith
  -- the half-time constant K² = C S^(-θ)
  have hSθ : 1 ≤ S ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hSpos hS1 (by linarith)
  have hK2 : 1 ≤ C * S ^ (-θ) := one_le_mul_of_one_le_of_one_le hC hSθ
  have hK20 : 0 ≤ C * S ^ (-θ) := by linarith
  have hK : 1 ≤ Real.sqrt (C * S ^ (-θ)) := Real.one_le_sqrt.mpr hK2
  have hpow : S ^ (-θ) * S = S ^ (1 - θ) := by
    have h := Real.rpow_add hSpos (-θ) 1
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have hsum0 : 0 ≤ ∑ i, Real.sqrt (w i) := Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _
  have hH' : ∑ i, Real.sqrt (w i) ≤ Real.sqrt (C * S ^ (-θ)) * Real.sqrt S :=
    calc ∑ i, Real.sqrt (w i) = Real.sqrt ((∑ i, Real.sqrt (w i)) ^ 2) :=
          (Real.sqrt_sq hsum0).symm
      _ ≤ Real.sqrt (C * S ^ (1 - θ)) := Real.sqrt_le_sqrt hH
      _ = Real.sqrt (C * S ^ (-θ)) * Real.sqrt S := by
          rw [← hpow, ← mul_assoc, Real.sqrt_mul hK20]
  have hst : 2 * ∑ i, w i * Real.log (1 / w i) ≤
      (1 + Real.log (2 * Real.sqrt (C * S ^ (-θ)) ^ 2) / Real.log (1 / A)) / (1 - A) ^ 2 *
        (A * Real.log (1 / A)) :=
    levels_logSlope_static w hw hw1 hK hA1 hH' (le_refl _)
  have hsq : Real.sqrt (C * S ^ (-θ)) ^ 2 = C * S ^ (-θ) := Real.sq_sqrt hK20
  have hlogA : 0 < Real.log (1 / A) := Real.log_pos (one_lt_one_div hApos hA1)
  have hloga' : 0 < Real.log (1 / a') := Real.log_pos (one_lt_one_div ha'0 (by linarith))
  have hlogmono : Real.log (1 / a') ≤ Real.log (1 / A) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hApos hA)
  have hCpos : 0 < C := by linarith
  have hSθpos : 0 < S ^ (-θ) := Real.rpow_pos_of_pos hSpos _
  have hlogK : Real.log (2 * (C * S ^ (-θ))) =
      Real.log 2 + Real.log C + θ * Real.log (1 / S) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hCpos.ne' hSθpos.ne',
      Real.log_rpow hSpos, one_div, Real.log_inv]
    ring
  have hlogS : Real.log (1 / S) ≤ Real.log 2 + Real.log (1 / A) := by
    have h2A : (1 : ℝ) / S ≤ 2 * (1 / A) := by
      rw [div_le_iff₀ hSpos]
      have e : 2 * (1 / A) * S = 2 * S / A := by ring
      rw [e, le_div_iff₀ hApos]
      linarith
    calc Real.log (1 / S) ≤ Real.log (2 * (1 / A)) := Real.log_le_log (by positivity) h2A
      _ = Real.log 2 + Real.log (1 / A) := Real.log_mul (by norm_num) (by positivity)
  have hlog2C : Real.log (2 ^ (1 + θ) * C) = (1 + θ) * Real.log 2 + Real.log C := by
    rw [Real.log_mul (by positivity) hCpos.ne', Real.log_rpow (by norm_num)]
  have hlog2C0 : 0 ≤ Real.log (2 ^ (1 + θ) * C) := by
    rw [hlog2C]
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hC0 : 0 ≤ Real.log C := Real.log_nonneg hC
    have h3 : 0 ≤ (1 + θ) * Real.log 2 := mul_nonneg (by linarith) h2
    linarith
  have hnum : Real.log (2 * Real.sqrt (C * S ^ (-θ)) ^ 2) ≤
      Real.log (2 ^ (1 + θ) * C) + θ * Real.log (1 / A) := by
    rw [hsq, hlogK, hlog2C]
    have h := mul_le_mul_of_nonneg_left hlogS hθ
    linarith
  have hfrac : 1 + Real.log (2 * Real.sqrt (C * S ^ (-θ)) ^ 2) / Real.log (1 / A) ≤
      1 + θ + Real.log (2 ^ (1 + θ) * C) / Real.log (1 / a') := by
    have h1 : Real.log (2 * Real.sqrt (C * S ^ (-θ)) ^ 2) / Real.log (1 / A) ≤
        (Real.log (2 ^ (1 + θ) * C) + θ * Real.log (1 / A)) / Real.log (1 / A) :=
      div_le_div_of_nonneg_right hnum hlogA.le
    have h2 : (Real.log (2 ^ (1 + θ) * C) + θ * Real.log (1 / A)) / Real.log (1 / A) =
        Real.log (2 ^ (1 + θ) * C) / Real.log (1 / A) + θ := by
      rw [add_div, mul_div_assoc, div_self hlogA.ne', mul_one]
    have h3 : Real.log (2 ^ (1 + θ) * C) / Real.log (1 / A) ≤
        Real.log (2 ^ (1 + θ) * C) / Real.log (1 / a') :=
      div_le_div_of_nonneg_left hlog2C0 hloga' hlogmono
    linarith
  have h1a' : 0 < 1 - a' := by linarith
  have hden : (1 - a') ^ 2 ≤ (1 - A) ^ 2 :=
    pow_le_pow_left₀ h1a'.le (by linarith) 2
  have hden0 : 0 < (1 - a') ^ 2 := by positivity
  have hY0 : 0 ≤ 1 + θ + Real.log (2 ^ (1 + θ) * C) / Real.log (1 / a') := by
    have h := div_nonneg hlog2C0 hloga'.le
    linarith
  have hconst : (1 + Real.log (2 * Real.sqrt (C * S ^ (-θ)) ^ 2) / Real.log (1 / A)) /
        (1 - A) ^ 2 ≤
      (1 + θ + Real.log (2 ^ (1 + θ) * C) / Real.log (1 / a')) / (1 - a') ^ 2 :=
    div_le_div₀ hY0 hfrac hden0 hden
  have hAL : 0 ≤ A * Real.log (1 / A) := mul_nonneg hApos.le hlogA.le
  exact le_trans hst (mul_le_mul_of_nonneg_right hconst hAL)

end Aperanton.GibbsDefectControl

#print axioms Aperanton.GibbsDefectControl.halfTime_jensen
#print axioms Aperanton.GibbsDefectControl.halfSum_sq_le
#print axioms Aperanton.GibbsDefectControl.halfSum_sq_eq_of_const
#print axioms Aperanton.GibbsDefectControl.halfTime_le_count
#print axioms Aperanton.GibbsDefectControl.defect_le_two_mul_sum
#print axioms Aperanton.GibbsDefectControl.two_mul_sum_le_of_defect
#print axioms Aperanton.GibbsDefectControl.levels_logSlope_static
#print axioms Aperanton.GibbsDefectControl.levelDefect_eq_static
#print axioms Aperanton.GibbsDefectControl.levelDefect_deriv_le
#print axioms Aperanton.GibbsDefectControl.levelDefect_logSlope
#print axioms Aperanton.GibbsDefectControl.logSlope_of_aggregate
#print axioms Aperanton.GibbsDefectControl.levels_logSlope_static_holder
