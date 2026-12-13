/-
  Aperanton/GibbsEnergyDefectBound.lean -- THE ENERGY–DEFECT BOUND THAT IS TRUE, THE ENTROPY IDENTITY
  BEHIND IT, AND THE STEP FROM A SLOPE BOUND TO A STRETCH OF COLDNESS.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 7 (staked before this module, commit 157a8ee18a); predictions D3, D4, D5.

  D3.  `energy_eq_entropy_sub_log`: for positive weights with sum `Z`,
       `∑ (w/Z) log (1/w) = ∑ p log (1/p) - log Z`, `p = w/Z`: the thermal energy above the vacuum,
       in units of the temperature, is the Shannon entropy of the weights less `log Z`.
  D4.  `sum_mul_log_inv_le`: `∑ w_k log (1/w_k) ≤ S log (M/S)` for `M` positive weights of sum `S`
       (Jensen for `t ↦ -t log t`).
       `log_one_add_le_defect`: `log (1 + S) ≤ log ((1 + S)² / (1 + ∑ w_k²))` for weights in `(0, 1]`.
       `energy_le_sum_mul_log`: `∑ (w_k/(1+S)) log (1/w_k) ≤ S log (M/S)`.
  D5.  `sublevel_stretch_strict`, `sublevel_stretch`: a differentiable `f` with `f b₀ ≤ c₀ ≤ c₁` whose
       derivative is at most `K > 0` wherever `b₀ ≤ x` and `f x ≤ c₁` stays `≤ c₁` on the closed
       interval `[b₀, b₀ + (c₁ - c₀)/K]`.
       `cold_stretch`: at `c₀ = 1/80`, `c₁ = 1/75` the stretch is `1/(1200 K)`.

  WHAT THIS IS NOT.  A bound on the slope of the swap defect of any lattice: the hypothesis `hslope`
  of D5 is the open inequality.  No transfer operator and no lattice is in this module.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.GibbsEnergyDefectControl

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

/-! ## D3. The entropy identity -/

/-- **THE THERMAL ENERGY IS THE ENTROPY OF THE WEIGHTS LESS `log Z`.** -/
theorem energy_eq_entropy_sub_log {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) :
    ∑ i, w i / (∑ j, w j) * Real.log (1 / w i) =
      ∑ i, w i / (∑ j, w j) * Real.log (1 / (w i / ∑ j, w j)) - Real.log (∑ j, w j) := by
  have hZ : 0 < ∑ j, w j := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hsum : ∑ i, w i / (∑ j, w j) = 1 := by
    rw [← Finset.sum_div, div_self hZ.ne']
  have hterm : ∀ i, w i / (∑ j, w j) * Real.log (1 / (w i / ∑ j, w j)) =
      w i / (∑ j, w j) * Real.log (∑ j, w j) + w i / (∑ j, w j) * Real.log (1 / w i) := by
    intro i
    rw [one_div_div, Real.log_div hZ.ne' (hw i).ne', one_div, Real.log_inv]
    ring
  have e : ∑ i, w i / (∑ j, w j) * Real.log (1 / (w i / ∑ j, w j)) =
      ∑ i, (w i / (∑ j, w j) * Real.log (∑ j, w j) +
        w i / (∑ j, w j) * Real.log (1 / w i)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [e, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  ring

/-! ## D4. The energy–defect bound that is true -/

/-- **JENSEN FOR `t ↦ t log (1/t)`**: `∑ w_k log (1/w_k) ≤ S log (M/S)`. -/
theorem sum_mul_log_inv_le {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ) (hw : ∀ k, 0 < w k) :
    ∑ k, w k * Real.log (1 / w k) ≤ (∑ k, w k) * Real.log (M / ∑ k, w k) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hM0 : (M : ℝ) ≠ 0 := hMr.ne'
  have hSpos : 0 < ∑ k, w k :=
    Finset.sum_pos (fun k _ ↦ hw k) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hS0 : (∑ k, w k) ≠ 0 := hSpos.ne'
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin M ↦ (1 / (M : ℝ))) (p := w) (fun _ _ ↦ one_div_nonneg.mpr hMr.le)
    (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hM0)
    (fun k _ ↦ (hw k).le)
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hJ
  have h1 : ∑ k, Real.negMulLog (w k) ≤ M * Real.negMulLog (1 / M * ∑ k, w k) := by
    have h := mul_le_mul_of_nonneg_left hJ hMr.le
    rwa [← mul_assoc, mul_one_div_cancel hM0, one_mul] at h
  have h2 : ∀ k, w k * Real.log (1 / w k) = Real.negMulLog (w k) := fun k ↦ by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  have hlog : Real.log (1 / M * ∑ k, w k) = -Real.log (M / ∑ k, w k) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  have h3 : (M : ℝ) * Real.negMulLog (1 / M * ∑ k, w k) =
      (∑ k, w k) * Real.log (M / ∑ k, w k) := by
    rw [Real.negMulLog, hlog]
    have hc : (M : ℝ) * (1 / M) = 1 := mul_one_div_cancel hM0
    calc (M : ℝ) * (-(1 / M * ∑ k, w k) * -Real.log (M / ∑ k, w k))
        = (M * (1 / M)) * ((∑ k, w k) * Real.log (M / ∑ k, w k)) := by ring
      _ = (∑ k, w k) * Real.log (M / ∑ k, w k) := by rw [hc, one_mul]
  calc ∑ k, w k * Real.log (1 / w k) = ∑ k, Real.negMulLog (w k) :=
        Finset.sum_congr rfl fun k _ ↦ h2 k
    _ ≤ M * Real.negMulLog (1 / M * ∑ k, w k) := h1
    _ = (∑ k, w k) * Real.log (M / ∑ k, w k) := h3

/-- **THE DEFECT IS AT LEAST `log (1 + S)`**, for excited weights in `(0, 1]`. -/
theorem log_one_add_le_defect {M : ℕ} (w : Fin M → ℝ) (hw : ∀ k, 0 < w k)
    (hw1 : ∀ k, w k ≤ 1) :
    Real.log (1 + ∑ k, w k) ≤ Real.log ((1 + ∑ k, w k) ^ 2 / (1 + ∑ k, w k ^ 2)) := by
  have hS0 : 0 ≤ ∑ k, w k := Finset.sum_nonneg fun k _ ↦ (hw k).le
  have hS2 : ∑ k, w k ^ 2 ≤ ∑ k, w k := Finset.sum_le_sum fun k _ ↦ by
    have h1 := hw k
    have h2 := hw1 k
    nlinarith
  have hS20 : 0 ≤ ∑ k, w k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hden : 0 < 1 + ∑ k, w k ^ 2 := by linarith
  refine Real.log_le_log (by linarith) ?_
  rw [le_div_iff₀ hden]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ∑ k, w k) (sub_nonneg.mpr hS2)]

/-- **THE ENERGY IS AT MOST `S log (M/S)`**: the bound carries the number of levels. -/
theorem energy_le_sum_mul_log {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ) (hw : ∀ k, 0 < w k)
    (hw1 : ∀ k, w k ≤ 1) :
    ∑ k, w k / (1 + ∑ j, w j) * Real.log (1 / w k) ≤
      (∑ k, w k) * Real.log (M / ∑ k, w k) := by
  have hS0 : 0 ≤ ∑ k, w k := Finset.sum_nonneg fun k _ ↦ (hw k).le
  refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (sum_mul_log_inv_le hM w hw)
  have hone : (1 : ℝ) ≤ 1 / w k := by
    rw [le_div_iff₀ (hw k)]
    linarith [hw1 k]
  exact mul_le_mul_of_nonneg_right (div_le_self (hw k).le (by linarith))
    (Real.log_nonneg hone)

/-! ## D5. From a slope bound to a stretch -/

/-- With a strictly larger slope `K₂`, the function stays under the line of slope `K₂`. -/
theorem sublevel_stretch_strict {f f' : ℝ → ℝ} {b₀ c₀ c₁ K K₂ : ℝ} (hK₂ : 0 < K₂)
    (hKK : K < K₂) (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f b₀ ≤ c₀)
    (hslope : ∀ x, b₀ ≤ x → f x ≤ c₁ → f' x ≤ K) :
    ∀ x ∈ Icc b₀ (b₀ + (c₁ - c₀) / K₂), f x ≤ c₀ + K₂ * (x - b₀) := by
  intro x hx
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt
  have hBcont : Continuous fun y : ℝ ↦ c₀ + K₂ * (y - b₀) := by fun_prop
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f')
    (B := fun y ↦ c₀ + K₂ * (y - b₀)) (B' := fun _ ↦ K₂) hcont.continuousOn
    (fun y _ ↦ (hf y).hasDerivWithinAt) (by simpa using h0) hBcont.continuousOn
    (fun y _ ↦ ?_) (fun y hy hfy ↦ ?_) hx
  · have h := ((((hasDerivAt_id' y).sub_const b₀).const_mul K₂).const_add c₀)
    simpa using h.hasDerivWithinAt
  · have hy2 : y - b₀ < (c₁ - c₀) / K₂ := by linarith [hy.2]
    have hmul : K₂ * (y - b₀) < c₁ - c₀ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hK₂).mp hy2
    have hB : c₀ + K₂ * (y - b₀) ≤ c₁ := by linarith
    exact lt_of_le_of_lt (hslope y hy.1 ((le_of_eq hfy).trans hB)) hKK

/-- **THE STRETCH**: `f ≤ c₁` on the closed interval `[b₀, b₀ + (c₁ - c₀)/K]`. -/
theorem sublevel_stretch {f f' : ℝ → ℝ} {b₀ c₀ c₁ K : ℝ} (hK : 0 < K) (hc : c₀ ≤ c₁)
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f b₀ ≤ c₀)
    (hslope : ∀ x, b₀ ≤ x → f x ≤ c₁ → f' x ≤ K) :
    ∀ x ∈ Icc b₀ (b₀ + (c₁ - c₀) / K), f x ≤ c₁ := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt
  have hopen : ∀ x ∈ Ico b₀ (b₀ + (c₁ - c₀) / K), f x ≤ c₁ := by
    intro x hx
    rcases hx.1.eq_or_lt with heq | hlt
    · rw [← heq]
      linarith
    · have hd : 0 < x - b₀ := sub_pos.mpr hlt
      have hx2 : x - b₀ < (c₁ - c₀) / K := by linarith [hx.2]
      have hmul : (x - b₀) * K < c₁ - c₀ := (lt_div_iff₀ hK).mp hx2
      have hcc : 0 < c₁ - c₀ := lt_of_le_of_lt (mul_nonneg hd.le hK.le) hmul
      have hK₂ : 0 < (c₁ - c₀) / (x - b₀) := div_pos hcc hd
      have hKK : K < (c₁ - c₀) / (x - b₀) :=
        (lt_div_iff₀ hd).mpr (by rw [mul_comm]; exact hmul)
      have hd0 : x - b₀ ≠ 0 := hd.ne'
      have hcc0 : c₁ - c₀ ≠ 0 := hcc.ne'
      have e2 : (c₁ - c₀) / ((c₁ - c₀) / (x - b₀)) = x - b₀ := by field_simp
      have hmem : x ∈ Icc b₀ (b₀ + (c₁ - c₀) / ((c₁ - c₀) / (x - b₀))) := by
        refine ⟨hx.1, ?_⟩
        rw [e2]
        linarith
      have h := sublevel_stretch_strict hK₂ hKK hf h0 hslope x hmem
      have e : (c₁ - c₀) / (x - b₀) * (x - b₀) = c₁ - c₀ := div_mul_cancel₀ _ hd0
      linarith
  intro x hx
  rcases hx.2.eq_or_lt with heq | hlt
  · by_cases hdeg : b₀ = b₀ + (c₁ - c₀) / K
    · have hxb : x = b₀ := by
        rw [heq]
        exact hdeg.symm
      rw [hxb]
      linarith
    · have hcl : closure (Ico b₀ (b₀ + (c₁ - c₀) / K)) ⊆ {y | f y ≤ c₁} :=
        closure_minimal (fun y hy ↦ hopen y hy) (isClosed_le hcont continuous_const)
      rw [closure_Ico hdeg] at hcl
      exact hcl hx
  · exact hopen x ⟨hx.1, hlt⟩

/-- **THE STRETCH AT THE BARS `1/80` AND `1/75`**: a slope at most `K` on the sublevel set keeps
the function at most `1/75` at `b₀ + 1/(1200 K)`. -/
theorem cold_stretch {f f' : ℝ → ℝ} {b₀ K : ℝ} (hK : 0 < K)
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f b₀ ≤ 1 / 80)
    (hslope : ∀ x, b₀ ≤ x → f x ≤ 1 / 75 → f' x ≤ K) :
    f (b₀ + 1 / (1200 * K)) ≤ 1 / 75 := by
  have h := sublevel_stretch hK (by norm_num : (1 / 80 : ℝ) ≤ 1 / 75) hf h0 hslope
  have hK12 : (0 : ℝ) < 1200 * K := mul_pos (by norm_num) hK
  have e : (1 / 75 - 1 / 80 : ℝ) / K = 1 / (1200 * K) := by
    rw [div_eq_div_iff hK.ne' hK12.ne']
    ring
  have hpos : (0 : ℝ) < 1 / (1200 * K) := one_div_pos.mpr hK12
  refine h _ ⟨by linarith, ?_⟩
  rw [e]

end Aperanton.GibbsDefectControl

#print axioms Aperanton.GibbsDefectControl.energy_eq_entropy_sub_log
#print axioms Aperanton.GibbsDefectControl.sum_mul_log_inv_le
#print axioms Aperanton.GibbsDefectControl.log_one_add_le_defect
#print axioms Aperanton.GibbsDefectControl.energy_le_sum_mul_log
#print axioms Aperanton.GibbsDefectControl.sublevel_stretch_strict
#print axioms Aperanton.GibbsDefectControl.sublevel_stretch
#print axioms Aperanton.GibbsDefectControl.cold_stretch
