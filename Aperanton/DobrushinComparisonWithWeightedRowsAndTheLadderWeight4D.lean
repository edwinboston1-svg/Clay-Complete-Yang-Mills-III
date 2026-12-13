/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SwapDefectFromTheConditionedFibreAtTheReferenceField4D

/-!
# Dobrushin's comparison with weighted rows, with no range condition, and the ladder weight
(`Aperanton.DobrushinComparisonWithWeightedRowsAndTheLadderWeight4D`, `DCW1` to `DCW4`)

The operator's plan for S2 of 2026-12-10, Stage 2, the repair of the error term of roots 1044,
1045 and 1049. Those roots bound the swap defect against the conditioned fibre with the sum of
the mixed dependence over ALL ordered pairs of base links: the number of links times a row sum.
A row sum of the size Dobrushin's condition asks (below 1) does not make that sum small. The
theorem that reads a row sum of that size is Dobrushin's comparison of two Gibbs weights. The
library's form of it, `Aperanton.Measure.comparison_level`, asks that the dependence matrix have
range one along a level function. The weight of the ladder at its base is not of finite range:
its dependence has a tail at every distance. This module proves the comparison with weighted
rows and no range condition, and reads it on the ladder weight.

## What it binds

`Aperanton.Measure.Weight`, `Obs`, `gibbs`, `Interdep`, `Discrep`, `OscBound`, `sweep` with
`oscBound_sweep`, `gibbs_sweep`, `abs_gibbs'_sweep_sub_le` (none of which asks a range), the
sweep matrices `Aperanton.stepB`, `applyB`, `removed` with `sum_removed_le` and
`applyB_iter_le`; `discrep_tilt`; the ladder weight `iterStapledBoltzmann4D` with root 1042's
`interdep_iterStapledBoltzmann4D_of_fibreCov_le` and root 1049's `KernelRatioCovBound`.

## What it proves

1. **`DCW1` (`rescaleC`, `sum_rescaleC_le`, `stepB_rescaleC`, `applyB_rescaleC`,
   `removed_rescaleC`).** THE WEIGHTS RESCALE THE SWEEP EXACTLY. For positive weights `w`, the
   matrix `C s t * w t / w s` has plain row sums at most `α` when `Σ_t C s t * w t ≤ α * w s`,
   and the sweep vectors of `C` at `d` are the sweep vectors of the rescaled matrix at `w * d`
   divided by `w`.
2. **`DCW2` (`comparison_weighted`).** DOBRUSHIN'S COMPARISON WITH WEIGHTED ROWS. For two
   weights, a dependence matrix `C` of the first with `Σ_t C s t * w t ≤ α * w s`, `α < 1`, a
   discrepancy `b` of the conditionals with `b t ≤ B * w t`, and an observable of oscillation
   `d`: the two Gibbs means differ by at most `B * (Σ_t w t * d t) / (1 - α)`. No level
   function and no range enter.
3. **`DCW3` (`comparison_tail`, `cov_weighted`).** THE TAIL FORM AND THE COVARIANCE. With
   `w = lam ^ level`, `1 ≤ lam`, an observable read at the levels up to `a` and a discrepancy
   at most `bmax` that vanishes below the level `a + R`: the means differ by at most
   `bmax * (Σ d) / lam ^ R / (1 - α)`. The covariance of an observable with a positive bounded
   function that reads a set of sites, in the same weights.
4. **`DCW4` (`abs_gibbs_sub_gibbs_ladderWeight_le`).** THE LADDER WEIGHT AGAINST ANY WEIGHT.
   FROM a bound `ε` of the fibre covariance of the kernel ratios of the bottom rung
   (`KernelRatioCovBound`) with `Σ_ℓ' exp (4 |aSeq 0| b) ε ℓ ℓ' w ℓ' ≤ α w ℓ`, `α < 1`: the mean
   of an observable under any weight on the base links differs from its mean under the ladder
   weight by at most `B * (Σ_ℓ w ℓ * d ℓ) / (1 - α)`, `B` the bound of the discrepancy of the
   conditionals in the weights `w`.

## Its strength

`DCW1` to `DCW3` have no hypothesis beyond the ones they name; the comparison is Dobrushin's
(1968), in the weighted form of the textbooks. `DCW4` holds FROM the covariance bound of the
kernel ratios; that bound is not proved here. No statement about the swap defect is proved
here: the comparison is the instrument that reads a row sum below 1, and the acts after it are
the split weight of the two half boxes on the links of the full box with its discrepancy away
from the seam, the oscillation of the pinned block of one plaquette, and the slope of the
defect in the coupling. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

section WeightedRows

variable {S : Type*}

/-! ## Section 1 (`DCW1`). The weights rescale the sweep exactly -/

/-- **`DCW1` (`rescaleC`).** The dependence matrix read in the weights `w`:
    `C s t * w t / w s`. -/
noncomputable def rescaleC (C : S → S → ℝ) (w : S → ℝ) : S → S → ℝ :=
  fun s t ↦ C s t * w t / w s

/-- **`DCW1` (`rescaleC_nonneg`).** -/
theorem rescaleC_nonneg (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (w : S → ℝ)
    (hw : ∀ s, 0 < w s) (s t : S) : 0 ≤ rescaleC C w s t :=
  div_nonneg (mul_nonneg (hC s t) (hw t).le) (hw s).le

/-- **`DCW1` (`sum_rescaleC_le`).** A weighted row bound of `C` is a plain row bound of the
    rescaled matrix. -/
theorem sum_rescaleC_le [Fintype S] (C : S → S → ℝ) (w : S → ℝ) (hw : ∀ s, 0 < w s) (α : ℝ)
    (hrow : ∀ s, ∑ t, C s t * w t ≤ α * w s) (s : S) : ∑ t, rescaleC C w s t ≤ α := by
  unfold rescaleC
  rw [← Finset.sum_div, div_le_iff₀ (hw s)]
  exact hrow s

/-- **`DCW1` (`stepB_rescaleC`).** One step of the sweep in the weights. -/
theorem stepB_rescaleC [Finite S] [DecidableEq S] (C : S → S → ℝ) (w : S → ℝ)
    (hw : ∀ s, 0 < w s) (s : S)
    (d : S → ℝ) :
    stepB (rescaleC C w) s (fun t ↦ w t * d t) = fun t ↦ w t * stepB C s d t := by
  have : Fintype S := Fintype.ofFinite S
  funext t
  by_cases h : t = s
  · subst h
    rw [stepB_self, stepB_self, mul_zero]
  · rw [stepB_of_ne _ _ _ h, stepB_of_ne _ _ _ h]
    have hws : w s ≠ 0 := (hw s).ne'
    have h1 : rescaleC C w s t * (w s * d s) = w t * (C s t * d s) := by
      unfold rescaleC
      rw [div_mul_eq_mul_div, div_eq_iff hws]
      ring
    change w t * d t + rescaleC C w s t * (w s * d s) = w t * (d t + C s t * d s)
    rw [h1]
    ring

/-- **`DCW1` (`applyB_rescaleC`).** The bound vector after a sweep, in the weights. -/
theorem applyB_rescaleC [Finite S] [DecidableEq S] (C : S → S → ℝ) (w : S → ℝ)
    (hw : ∀ s, 0 < w s)
    (L : List S) :
    ∀ (d : S → ℝ) (t : S),
      applyB (rescaleC C w) L (fun t ↦ w t * d t) t = w t * applyB C L d t := by
  induction L with
  | nil => intro d t; rfl
  | cons s L ih =>
    intro d t
    change applyB (rescaleC C w) L (stepB (rescaleC C w) s (fun t ↦ w t * d t)) t =
      w t * applyB C L (stepB C s d) t
    rw [stepB_rescaleC C w hw s d]
    exact ih (stepB C s d) t

/-- **`DCW1` (`removed_rescaleC`).** The mass removed by a sweep, in the weights. -/
theorem removed_rescaleC [Finite S] [DecidableEq S] (C : S → S → ℝ) (w : S → ℝ)
    (hw : ∀ s, 0 < w s)
    (L : List S) :
    ∀ (d : S → ℝ) (t : S),
      removed (rescaleC C w) L (fun t ↦ w t * d t) t = w t * removed C L d t := by
  induction L with
  | nil =>
    intro d t
    change (0 : ℝ) = w t * 0
    rw [mul_zero]
  | cons s L ih =>
    intro d t
    change (if t = s then w s * d s else 0) +
        removed (rescaleC C w) L (stepB (rescaleC C w) s (fun t ↦ w t * d t)) t =
      w t * ((if t = s then d s else 0) + removed C L (stepB C s d) t)
    rw [stepB_rescaleC C w hw s d, ih (stepB C s d) t]
    split_ifs with h
    · subst h
      ring
    · ring

/-! ## Section 2 (`DCW2`). The comparison with weighted rows -/

variable [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G}
  [IsProbabilityMeasure μ] [Nonempty G]

/-- **`DCW2` (`comparison_weighted`).** DOBRUSHIN'S COMPARISON WITH WEIGHTED ROWS AND NO RANGE
    CONDITION. Two weights; a dependence matrix `C` of the first whose rows in the positive
    weights `w` are at most `α < 1`; a discrepancy `b` of the one-site conditionals of the two
    weights with `b t ≤ B * w t`; an observable `f` of oscillation `d`. Then the two Gibbs
    means of `f` differ by at most `B * (Σ_t w t * d t) / (1 - α)`. -/
theorem comparison_weighted {W W' : (S → G) → ℝ} {m M m' M' : ℝ} (hW : Weight W m M)
    (hW' : Weight W' m' M') (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t)
    (hCW : Interdep μ W C) (w : S → ℝ) (hw : ∀ s, 0 < w s) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t * w t ≤ α * w s) (b : S → ℝ)
    (hb : Discrep μ W W' b) {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (d : S → ℝ)
    (hfd : OscBound f d) (B : ℝ) (hB0 : 0 ≤ B) (hbB : ∀ t, b t ≤ B * w t) :
    |gibbs μ W' f - gibbs μ W f| ≤ B * (∑ t, w t * d t) / (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  have hd0 : ∀ t, 0 ≤ d t := oscBound_nonneg hfd
  have hwd0 : ∀ t, 0 ≤ w t * d t := fun t ↦ mul_nonneg (hw t).le (hd0 t)
  have hC' : ∀ s t, 0 ≤ rescaleC C w s t := rescaleC_nonneg C hC w hw
  have hrow' : ∀ s, ∑ t, rescaleC C w s t ≤ α := sum_rescaleC_le C w hw α hrow
  have hT0 : 0 ≤ ∑ t, w t * d t := Finset.sum_nonneg fun t _ ↦ hwd0 t
  have hκ0 : 0 ≤ ∑ t, (w t)⁻¹ := Finset.sum_nonneg fun t _ ↦ (inv_pos.mpr (hw t)).le
  have hm : ∀ n : ℕ, |gibbs μ W' f - gibbs μ W f| ≤
      B * (∑ t, w t * d t) / (1 - α) +
        α ^ n * ((∑ t, (w t)⁻¹) * ∑ t, w t * d t) := by
    intro n
    have hA := abs_gibbs'_sweep_sub_le hW hW' C hCW b hb (fullSweeps S n) hf d hfd
    have hrem0 := removed_nonneg C hC (fullSweeps S n) d hd0
    have hremsum : ∑ t, b t * removed C (fullSweeps S n) d t ≤
        B * (∑ t, w t * d t) / (1 - α) := by
      calc ∑ t, b t * removed C (fullSweeps S n) d t
          ≤ ∑ t, B * removed (rescaleC C w) (fullSweeps S n) (fun t ↦ w t * d t) t := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [removed_rescaleC C w hw (fullSweeps S n) d t]
            calc b t * removed C (fullSweeps S n) d t
                ≤ B * w t * removed C (fullSweeps S n) d t :=
                  mul_le_mul_of_nonneg_right (hbB t) (hrem0 t)
              _ = B * (w t * removed C (fullSweeps S n) d t) := by ring
        _ = B * ∑ t, removed (rescaleC C w) (fullSweeps S n) (fun t ↦ w t * d t) t := by
            rw [Finset.mul_sum]
        _ ≤ B * ((∑ t, w t * d t) / (1 - α)) :=
            mul_le_mul_of_nonneg_left
              (sum_removed_le (rescaleC C w) hC' α hα1 hrow' (fullSweeps S n) _ hwd0) hB0
        _ = B * (∑ t, w t * d t) / (1 - α) := by ring
    have hBn : |gibbs μ W' (sweep μ W (fullSweeps S n) f) -
        gibbs μ W (sweep μ W (fullSweeps S n) f)| ≤
        α ^ n * ((∑ t, (w t)⁻¹) * ∑ t, w t * d t) := by
      have hosc := oscBound_sweep hW C hCW (fullSweeps S n) hf d hfd
      have hglob := fun ω ω' ↦ abs_sub_le_sum_osc _ _ hosc ω ω'
      refine le_trans
        (abs_gibbs_sub_gibbs_le hW hW' (sweep_obs hW (fullSweeps S n) hf) _ hglob) ?_
      have hiter := applyB_iter_le (rescaleC C w) hC' α hα0 hα1.le hrow' n
        (fun t ↦ w t * d t) hwd0
      have happ0 := applyB_nonneg (rescaleC C w) hC' (fullSweeps S n)
        (fun t ↦ w t * d t) hwd0
      calc ∑ t, applyB C (fullSweeps S n) d t
          = ∑ t, (w t)⁻¹ *
              applyB (rescaleC C w) (fullSweeps S n) (fun t ↦ w t * d t) t := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [applyB_rescaleC C w hw (fullSweeps S n) d t, ← mul_assoc,
              inv_mul_cancel₀ (hw t).ne', one_mul]
        _ ≤ ∑ t, (w t)⁻¹ *
              ∑ u, applyB (rescaleC C w) (fullSweeps S n) (fun t ↦ w t * d t) u := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun u _ ↦ happ0 u) (Finset.mem_univ t))
              (inv_pos.mpr (hw t)).le
        _ = (∑ t, (w t)⁻¹) *
              ∑ u, applyB (rescaleC C w) (fullSweeps S n) (fun t ↦ w t * d t) u := by
            rw [Finset.sum_mul]
        _ ≤ (∑ t, (w t)⁻¹) * (α ^ n * ∑ t, w t * d t) :=
            mul_le_mul_of_nonneg_left hiter hκ0
        _ = α ^ n * ((∑ t, (w t)⁻¹) * ∑ t, w t * d t) := by ring
    rw [gibbs_sweep hW (fullSweeps S n) hf] at hBn
    calc |gibbs μ W' f - gibbs μ W f|
        = |(gibbs μ W' f - gibbs μ W' (sweep μ W (fullSweeps S n) f)) +
            (gibbs μ W' (sweep μ W (fullSweeps S n) f) - gibbs μ W f)| := by
          rw [sub_add_sub_cancel]
      _ ≤ |gibbs μ W' f - gibbs μ W' (sweep μ W (fullSweeps S n) f)| +
            |gibbs μ W' (sweep μ W (fullSweeps S n) f) - gibbs μ W f| := abs_add_le _ _
      _ ≤ B * (∑ t, w t * d t) / (1 - α) +
            α ^ n * ((∑ t, (w t)⁻¹) * ∑ t, w t * d t) :=
          add_le_add (le_trans hA hremsum) hBn
  by_contra hcon
  rw [not_le] at hcon
  rcases (mul_nonneg hκ0 hT0).lt_or_eq with hpos | hzero
  · have hεpos : 0 < (|gibbs μ W' f - gibbs μ W f| - B * (∑ t, w t * d t) / (1 - α)) /
        ((∑ t, (w t)⁻¹) * ∑ t, w t * d t) := div_pos (by linarith) hpos
    obtain ⟨n, hnε⟩ := exists_pow_lt_of_lt_one hεpos hα1
    have h2 := mul_lt_mul_of_pos_right hnε hpos
    rw [div_mul_cancel₀ _ hpos.ne'] at h2
    linarith [hm n]
  · have h0 := hm 0
    rw [← hzero, mul_zero, add_zero] at h0
    linarith

/-! ## Section 3 (`DCW3`). The tail form and the covariance -/

/-- **`DCW3` (`comparison_tail`).** THE TAIL FORM. With the weights `lam ^ φ t` of a level
    function `φ`, `1 ≤ lam`, rows `Σ_t C s t * lam ^ φ t ≤ α * lam ^ φ s`, an observable whose
    oscillation vanishes above the level `a`, and a discrepancy at most `bmax` that is not
    positive below the level `a + R`: the two Gibbs means differ by at most
    `bmax * (Σ d) / lam ^ R / (1 - α)`. The matrix may join any two levels. -/
theorem comparison_tail {W W' : (S → G) → ℝ} {m M m' M' : ℝ} (hW : Weight W m M)
    (hW' : Weight W' m' M') (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t)
    (hCW : Interdep μ W C) (φ : S → ℕ) (lam : ℝ) (hlam : 1 ≤ lam) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t * lam ^ φ t ≤ α * lam ^ φ s) (b : S → ℝ)
    (hb : Discrep μ W W' b) (bmax : ℝ) (hbmax0 : 0 ≤ bmax) (hbmax : ∀ t, b t ≤ bmax)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (d : S → ℝ) (hfd : OscBound f d) (a R : ℕ)
    (hd : ∀ t, a < φ t → d t = 0) (hbR : ∀ t, φ t < a + R → b t ≤ 0) :
    |gibbs μ W' f - gibbs μ W f| ≤ bmax * (∑ t, d t) / lam ^ R / (1 - α) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos hlam
  have h1α : 0 < 1 - α := by linarith
  have hd0 : ∀ t, 0 ≤ d t := oscBound_nonneg hfd
  have hBnn : 0 ≤ bmax / lam ^ (a + R) := div_nonneg hbmax0 (pow_pos hlam0 _).le
  have hmain := comparison_weighted hW hW' C hC hCW (fun t ↦ lam ^ φ t)
    (fun t ↦ pow_pos hlam0 _) α hα0 hα1 hrow b hb hf d hfd (bmax / lam ^ (a + R)) hBnn
    (fun t ↦ by
      show b t ≤ bmax / lam ^ (a + R) * lam ^ φ t
      by_cases ht : φ t < a + R
      · exact le_trans (hbR t ht) (mul_nonneg hBnn (pow_pos hlam0 _).le)
      · have hle : lam ^ (a + R) ≤ lam ^ φ t := pow_le_pow_right₀ hlam (not_lt.mp ht)
        calc b t ≤ bmax := hbmax t
          _ = bmax / lam ^ (a + R) * lam ^ (a + R) := by
              rw [div_mul_cancel₀ _ (pow_pos hlam0 _).ne']
          _ ≤ bmax / lam ^ (a + R) * lam ^ φ t := mul_le_mul_of_nonneg_left hle hBnn)
  have hsum : ∑ t, lam ^ φ t * d t ≤ lam ^ a * ∑ t, d t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases ht : a < φ t
    · rw [hd t ht, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam (not_lt.mp ht)) (hd0 t)
  have hx : bmax / (lam ^ a * lam ^ R) * (lam ^ a * ∑ t, d t) =
      bmax * (∑ t, d t) / lam ^ R := by
    rw [div_mul_eq_mul_div,
      div_eq_div_iff (mul_pos (pow_pos hlam0 a) (pow_pos hlam0 R)).ne'
        (pow_pos hlam0 R).ne']
    ring
  refine le_trans hmain ?_
  calc bmax / lam ^ (a + R) * (∑ t, lam ^ φ t * d t) / (1 - α)
      ≤ bmax / lam ^ (a + R) * (lam ^ a * ∑ t, d t) / (1 - α) := by
        rw [div_eq_mul_inv, div_eq_mul_inv (bmax / lam ^ (a + R) * (lam ^ a * ∑ t, d t))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hBnn)
          (inv_nonneg.mpr h1α.le)
    _ = bmax * (∑ t, d t) / lam ^ R / (1 - α) := by rw [pow_add, hx]

/-- **`DCW3` (`cov_weighted`).** THE COVARIANCE WITH WEIGHTED ROWS. An observable `f` of
    oscillation `d` and a positive bounded `g` that reads the sites of `reads`, with
    `1 ≤ B * w t` at every site that `g` reads: the covariance of `f` and `g` is at most the
    mean of `g` times `B * (Σ_t w t * d t) / (1 - α)`. -/
theorem cov_weighted {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (C : S → S → ℝ)
    (hC : ∀ s t, 0 ≤ C s t) (hCW : Interdep μ W C) (w : S → ℝ) (hw : ∀ s, 0 < w s)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t * w t ≤ α * w s)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (d : S → ℝ) (hfd : OscBound f d)
    {g : (S → G) → ℝ} {mg Mg : ℝ} (hg : Weight g mg Mg) (reads : S → Prop)
    (hfree : ∀ s, ¬ reads s → ∀ ω x, g (Function.update ω s x) = g ω)
    (B : ℝ) (hB0 : 0 ≤ B) (hreadsB : ∀ t, reads t → 1 ≤ B * w t) :
    |gibbs μ W (fun ω ↦ f ω * g ω) - gibbs μ W f * gibbs μ W g| ≤
      gibbs μ W g * (B * (∑ t, w t * d t) / (1 - α)) := by
  classical
  have hW' : Weight (fun ω ↦ g ω * W ω) (mg * m) (Mg * M) :=
    ⟨hg.meas.mul hW.meas, mul_pos hg.mpos hW.mpos,
      fun ω ↦ mul_le_mul (hg.lo ω) (hW.lo ω) hW.mpos.le (hg.pos ω).le,
      fun ω ↦ mul_le_mul (hg.hi ω) (hW.hi ω) (hW.pos ω).le
        (le_trans (hg.pos ω).le (hg.hi ω))⟩
  have hgobs : Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  have hZ := integral_W_pos (μ := μ) hW
  have hgpos : 0 < gibbs μ W g :=
    lt_of_lt_of_le hg.mpos (le_gibbs_of_le hW hgobs mg hg.lo)
  have hne := hgpos.ne'
  have htilt : gibbs μ (fun ω ↦ g ω * W ω) f =
      gibbs μ W (fun ω ↦ f ω * g ω) / gibbs μ W g := by
    simp only [gibbs]
    have hnum : ∫ ω, g ω * W ω * f ω ∂(conf μ) = ∫ ω, W ω * (f ω * g ω) ∂(conf μ) := by
      apply integral_congr_ae; filter_upwards with ω; ring
    have hden : ∫ ω, g ω * W ω ∂(conf μ) = ∫ ω, W ω * g ω ∂(conf μ) := by
      apply integral_congr_ae; filter_upwards with ω; ring
    rw [hnum, hden, div_div_div_cancel_right₀ hZ.ne']
  have hcomp := comparison_weighted hW hW' C hC hCW w hw α hα0 hα1 hrow
    (fun s ↦ if reads s then 1 else 0) (discrep_tilt hW hg reads hfree) hf d hfd B hB0
    (fun t ↦ by
      show (if reads t then (1 : ℝ) else 0) ≤ B * w t
      split_ifs with h
      · exact hreadsB t h
      · exact mul_nonneg hB0 (hw t).le)
  rw [htilt] at hcomp
  have hkey : gibbs μ W (fun ω ↦ f ω * g ω) - gibbs μ W f * gibbs μ W g =
      gibbs μ W g * (gibbs μ W (fun ω ↦ f ω * g ω) / gibbs μ W g - gibbs μ W f) := by
    rw [mul_sub, mul_div_cancel₀ _ hne]
    ring
  rw [hkey, abs_mul, abs_of_pos hgpos]
  exact mul_le_mul_of_nonneg_left hcomp hgpos.le

end WeightedRows

end Aperanton.Measure

namespace Aperanton.DobrushinComparisonWithWeightedRowsAndTheLadderWeight4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.SwapDefectFromTheConditionedFibreAtTheReferenceField4D

noncomputable section

/-! ## Section 4 (`DCW4`). The ladder weight against any weight -/

/-- **`DCW4` (`abs_gibbs_sub_gibbs_ladderWeight_le`).** THE LADDER WEIGHT AGAINST ANY WEIGHT,
    WITH NO RANGE CONDITION. FROM a bound `ε` of the fibre covariance of the kernel ratios of
    the bottom rung of the ladder of depth `r + 1` whose rows in the positive weights `w` are
    at most `α < 1` after the factor `exp (4 |aSeq 0| b)`: for every weight `W'` on the base
    links whose one-link conditionals are within `bd ℓ ≤ B * w ℓ` of the ladder's, and every
    observable `f` of oscillation `d`, the mean of `f` under `W'` is within
    `B * (Σ_ℓ w ℓ * d ℓ) / (1 - α)` of its mean under the ladder weight. -/
theorem abs_gibbs_sub_gibbs_ladderWeight_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) {ε : Link4D Nc → Link4D Nc → ℝ} (hε : ∀ ℓ ℓ', 0 ≤ ε ℓ ℓ')
    (hcov : KernelRatioCovBound G s aSeq β₀ Nc r ε) (w : Link4D Nc → ℝ)
    (hw : ∀ ℓ, 0 < w ℓ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrow : ∀ ℓ, ∑ ℓ', Real.exp (4 * (|aSeq 0| * b)) * ε ℓ ℓ' * w ℓ' ≤ α * w ℓ)
    {W' : (Link4D Nc → G) → ℝ} {m' M' : ℝ} (hW' : Aperanton.Measure.Weight W' m' M')
    (bd : Link4D Nc → ℝ)
    (hbd : Aperanton.Measure.Discrep (probHaar G)
      (iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1)) W' bd)
    {f : (Link4D Nc → G) → ℝ} {K : ℝ} (hf : Aperanton.Measure.Obs f K)
    (d : Link4D Nc → ℝ) (hfd : Aperanton.Measure.OscBound f d) (B : ℝ) (hB0 : 0 ≤ B)
    (hbB : ∀ ℓ, bd ℓ ≤ B * w ℓ) :
    |Aperanton.Measure.gibbs (probHaar G) W' f -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1)) f| ≤
      B * (∑ ℓ, w ℓ * d ℓ) / (1 - α) := by
  obtain ⟨m, M, hW⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ Nc (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ Nc (r + 1) V)
  exact Aperanton.Measure.comparison_weighted hW hW'
    (fun ℓ ℓ' ↦ Real.exp (4 * (|aSeq 0| * b)) * ε ℓ ℓ')
    (fun ℓ ℓ' ↦ mul_nonneg (Real.exp_pos _).le (hε ℓ ℓ'))
    (interdep_iterStapledBoltzmann4D_of_fibreCov_le G hs hb aSeq β₀ Nc r ε hε hcov)
    w hw α hα0 hα1 hrow bd hbd hf d hfd B hB0 hbB

end

end Aperanton.DobrushinComparisonWithWeightedRowsAndTheLadderWeight4D
