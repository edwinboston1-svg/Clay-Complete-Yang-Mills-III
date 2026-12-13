/-
  Aperanton/OffDiagBumpCompare4D.lean -- ROW E6 (i) OF THE CLAY SPEC PAGE'S SECTION 56: THE FUNCTIONS OF
  THE WORDS OF TWO BUMPS ARE NEAR ONE ANOTHER ON THE TUBE, BY THE SUM OF THE TWO RADII.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 56
  (staked alone, `b2a18acd41`, 2026-11-18 10:16 EST, before any line of this file), row E6 (i) and
  its by-hand proof in 56.4.

  The objects.
   `TP m`: the gaps and the complex translations of a word of `m + 1` letters.  `realPt t y`: a
   real point.  `shiftPt h`: the real point of the differences of a configuration `h`.
   `tubeNarrow m ρ`: the tube narrowed by `ρ`, `eucl (Im w_j) + ρ < Re ζ_j`; open, convex.
   `rad s₀ n = min (2^{-n}) (s₀ / 2)`: the radius of the bump of index `n`; `Pn`: the product of
   the bumps of that radius; `Gn`: the function of the word of that bump (`wordG` of
   `bumpLetterM s₀ (rad s₀ n)`).
   `tubeAvg ω G p = ∫ ω(h) G (p + shiftPt h) dh`: the average `H` of 56.4.

  What is proved, with no datum.
   `eucl_combo_le`, `convex_tubeNarrow`, `isOpen_tubeNarrow`, `exists_margin`;
   `eqOn_tubeNarrow`: two functions differentiable over `ℂ` on the narrowed tube that agree at its
   real points agree on it (row E1 on the line through the real and the imaginary part);
   `time_sep`, `sep_of_gapD`: a configuration whose consecutive time differences are at least `c`
   has its points pairwise at distance `c`; `gapT_wposCfg`, `gapY_wposCfg`, `gapD_wposCfg`: the
   configuration of the positions of a word has the gaps it was made of.
  What is proved for a family with the laws of a limit, the invariance under `O(4)` and reality.
   `tubeAvg_real`: at the real point of the gaps of `q`, the average of `Gn n` against `Pn n'` is
       `∫ Pn n' (u − q) · S (m+1) (Ψ^n_u) du`  (row E4's second sentence under the integral).
   `superpos_comm`: that integral does not change when `n` and `n'` are exchanged (rows E3 (a)
       and E2).
   `tubeAvg_eq`: so the two averages are one function on the tube narrowed by
       `4 (rad n + rad n')` (row E1).
   `norm_tubeAvg_sub_le`: an average is within `(2 M / ϱ) · 2 rad n'` of the function, where the
       function is bounded by `M` on a ball of radius `ϱ` (row E5).
   E6 (i)  `norm_Gn_sub_le`: around a point `p₀` of the tube with the margin `g₀`, with
       `δ = min 1 (g₀ / 16)`: there is `C` such that for all `n`, `n'` with
       `16 (rad n + rad n') ≤ δ` and `4 (rad n + rad n') ≤ s₀`, and all `p` within `δ / 2` of `p₀`,
           `‖Gn n p − Gn n' p‖ ≤ C (rad n + rad n')`.

  Against the stake: the tube is narrowed by `4 (r_n + r_{n'})` where 56.4 writes `2 r`; the
  radii are `min (2^{-n}) (s₀ / 2)` so that every index gives a letter; the bound is stated around
  each point of the tube, which is what the limit consumes, and not on a box.
  NOT proved here: rows E6 (ii), E6 (iii), E7.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBumpWords4D
import Aperanton.TubeAverageTools

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory Metric

namespace Aperanton.OffDiagTimeGap

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime
open Aperanton.MellinGap (tubeSet eucl eucl_nonneg eucl_le_add isOpen_tubeSet tube_box)
open Aperanton.OffDiagL1 (svN shellS mem_shellS clsCLM superposition_eq)
open Aperanton.L1Translates (trS trCls integral_smul_trCls_comm integrable_smul_trCls)
open Aperanton.HolomorphicLimit (eq_of_eq_on_real_line norm_average_sub_le
  differentiableOn_average continuous_average_integrand)

noncomputable section

/-! ## The points of the gaps -/

/-- The gaps and the complex translations of a word of `m + 1` letters. -/
abbrev TP (m : ℕ) : Type := (Fin m → ℂ) × (Fin m → Fin 3 → ℂ)

/-- The time differences of a configuration. -/
def gapD {m : ℕ} (u : SpacetimeN (m + 1)) (j : Fin m) : ℝ := u j.succ 0 - u j.castSucc 0

/-- A real point of the gaps and the translations. -/
def realPt {m : ℕ} (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) : TP m :=
  (fun j ↦ ((t j : ℝ) : ℂ), fun j k ↦ ((y j k : ℝ) : ℂ))

/-- The real point of the differences of a configuration. -/
def shiftPt {m : ℕ} (h : SpacetimeN (m + 1)) : TP m := realPt (gapD h) (gapY h)

lemma realPt_add {m : ℕ} (t t' : Fin m → ℝ) (y y' : Fin m → Fin 3 → ℝ) :
    realPt t y + realPt t' y' = realPt (fun j ↦ t j + t' j) (fun j k ↦ y j k + y' j k) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
  · show ((t j : ℝ) : ℂ) + ((t' j : ℝ) : ℂ) = ((t j + t' j : ℝ) : ℂ)
    rw [Complex.ofReal_add]
  · show ((y j k : ℝ) : ℂ) + ((y' j k : ℝ) : ℂ) = ((y j k + y' j k : ℝ) : ℂ)
    rw [Complex.ofReal_add]

lemma gapT_add (s₀ : ℝ) {m : ℕ} (q h : SpacetimeN (m + 1)) (j : Fin m) :
    gapT s₀ (q + h) j = gapT s₀ q j + gapD h j := by
  show q j.succ 0 + h j.succ 0 - (q j.castSucc 0 + h j.castSucc 0) - 2 * s₀ =
    q j.succ 0 - q j.castSucc 0 - 2 * s₀ + (h j.succ 0 - h j.castSucc 0)
  ring

lemma gapY_add {m : ℕ} (q h : SpacetimeN (m + 1)) (j : Fin m) (k : Fin 3) :
    gapY (q + h) j k = gapY q j k + gapY h j k := by
  show q j.succ k.succ + h j.succ k.succ - (q j.castSucc k.succ + h j.castSucc k.succ) =
    q j.succ k.succ - q j.castSucc k.succ + (h j.succ k.succ - h j.castSucc k.succ)
  ring

/-- The gaps of a sum of two configurations. -/
lemma gapPt_add (s₀ : ℝ) {m : ℕ} (q h : SpacetimeN (m + 1)) :
    realPt (gapT s₀ (q + h)) (gapY (q + h)) = realPt (gapT s₀ q) (gapY q) + shiftPt h := by
  show _ = realPt (gapT s₀ q) (gapY q) + realPt (gapD h) (gapY h)
  rw [realPt_add]
  congr 1
  · funext j
    exact gapT_add s₀ q h j
  · funext j k
    exact gapY_add q h j k

/-! ## The size of a shift -/

lemma abs_coord_le_of_norm {n : ℕ} {h : SpacetimeN n} {ε : ℝ} (hh : ‖h‖ ≤ ε) (k : Fin n)
    (μ : Fin 4) : |h k μ| ≤ ε := by
  have h1 : ‖h k μ‖ ≤ ‖h k‖ := norm_le_pi_norm (h k) μ
  have h2 : ‖h k‖ ≤ ‖h‖ := norm_le_pi_norm h k
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (h2.trans hh)

lemma abs_gapD_le {m : ℕ} {h : SpacetimeN (m + 1)} {ε : ℝ} (hh : ‖h‖ ≤ ε) (j : Fin m) :
    |gapD h j| ≤ 2 * ε := by
  have h1 := abs_sub (h j.succ 0) (h j.castSucc 0)
  have h2 := abs_coord_le_of_norm hh j.succ 0
  have h3 := abs_coord_le_of_norm hh j.castSucc 0
  show |h j.succ 0 - h j.castSucc 0| ≤ 2 * ε
  linarith

lemma abs_gapY_le {m : ℕ} {h : SpacetimeN (m + 1)} {ε : ℝ} (hh : ‖h‖ ≤ ε) (j : Fin m)
    (k : Fin 3) : |gapY h j k| ≤ 2 * ε := by
  have h1 := abs_sub (h j.succ k.succ) (h j.castSucc k.succ)
  have h2 := abs_coord_le_of_norm hh j.succ k.succ
  have h3 := abs_coord_le_of_norm hh j.castSucc k.succ
  show |h j.succ k.succ - h j.castSucc k.succ| ≤ 2 * ε
  linarith

lemma norm_shiftPt_le {m : ℕ} {h : SpacetimeN (m + 1)} {ε : ℝ} (hε : 0 ≤ ε) (hh : ‖h‖ ≤ ε) :
    ‖shiftPt h‖ ≤ 2 * ε := by
  have h2ε : (0 : ℝ) ≤ 2 * ε := by linarith
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg h2ε).mpr fun j ↦ ?_
    show ‖((gapD h j : ℝ) : ℂ)‖ ≤ 2 * ε
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_gapD_le hh j
  · refine (pi_norm_le_iff_of_nonneg h2ε).mpr fun j ↦
      (pi_norm_le_iff_of_nonneg h2ε).mpr fun k ↦ ?_
    show ‖((gapY h j k : ℝ) : ℂ)‖ ≤ 2 * ε
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_gapY_le hh j k

lemma continuous_shiftPt (m : ℕ) : Continuous (shiftPt : SpacetimeN (m + 1) → TP m) :=
  Continuous.prodMk
    (continuous_pi fun j ↦ Complex.continuous_ofReal.comp
      (Continuous.sub (f := fun a : SpacetimeN (m + 1) ↦ a j.succ 0)
        (g := fun a : SpacetimeN (m + 1) ↦ a j.castSucc 0)
        ((continuous_apply (0 : Fin 4)).comp (continuous_apply j.succ))
        ((continuous_apply (0 : Fin 4)).comp (continuous_apply j.castSucc))))
    (continuous_pi fun j ↦ continuous_pi fun k ↦ Complex.continuous_ofReal.comp
      (Continuous.sub (f := fun a : SpacetimeN (m + 1) ↦ a j.succ k.succ)
        (g := fun a : SpacetimeN (m + 1) ↦ a j.castSucc k.succ)
        ((continuous_apply k.succ).comp (continuous_apply j.succ))
        ((continuous_apply k.succ).comp (continuous_apply j.castSucc))))

/-! ## The Euclidean length of a combination -/

lemma eucl_abs_mul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    eucl (fun k ↦ c * x k) = |c| * eucl x := by
  have h : ∑ k, (c * x k) ^ 2 = c ^ 2 * ∑ k, x k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  show Real.sqrt (∑ k, (c * x k) ^ 2) = |c| * Real.sqrt (∑ k, x k ^ 2)
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma eucl_zero_fun (d : ℕ) : eucl (fun _ : Fin d ↦ (0 : ℝ)) = 0 := by
  show Real.sqrt (∑ _k : Fin d, (0 : ℝ) ^ 2) = 0
  simp

lemma eucl_combo_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : Fin d → ℝ) :
    eucl (fun k ↦ a * x k + b * y k) ≤ a * eucl x + b * eucl y := by
  have h : eucl (fun k ↦ a * x k + b * y k) ≤
      eucl (fun k ↦ a * x k) + eucl (fun k ↦ a * x k - (a * x k + b * y k)) :=
    eucl_le_add (fun k ↦ a * x k) (fun k ↦ a * x k + b * y k)
  have e : (fun k ↦ a * x k - (a * x k + b * y k)) = fun k ↦ (-b) * y k := by
    funext k
    ring
  have h1 : eucl (fun k ↦ a * x k) = a * eucl x :=
    (eucl_abs_mul a x).trans (by rw [abs_of_nonneg ha])
  have h2 : eucl (fun k ↦ a * x k - (a * x k + b * y k)) = b * eucl y := by
    rw [e]
    exact (eucl_abs_mul (-b) y).trans (by rw [abs_neg, abs_of_nonneg hb])
  rw [h1, h2] at h
  exact h

/-! ## The narrowed tube -/

/-- The tube narrowed by `ρ`. -/
def tubeNarrow (m : ℕ) (ρ : ℝ) : Set (TP m) :=
  {p | ∀ j, eucl (fun k ↦ (p.2 j k).im) + ρ < (p.1 j).re}

lemma isOpen_tubeNarrow (m : ℕ) (ρ : ℝ) : IsOpen (tubeNarrow m ρ) := by
  have h : tubeNarrow m ρ = ⋂ j : Fin m,
      {p : TP m | eucl (fun k ↦ (p.2 j k).im) + ρ < (p.1 j).re} := by
    ext p
    exact ⟨fun hp ↦ Set.mem_iInter.mpr fun j ↦ hp j, fun hp j ↦ Set.mem_iInter.mp hp j⟩
  rw [h]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_lt ?_ ?_
  · unfold eucl
    fun_prop
  · fun_prop

lemma tubeNarrow_subset_tubeSet (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    tubeNarrow m ρ ⊆ tubeSet m 3 := fun p hp j ↦ by
  have h := hp j
  linarith

lemma convex_tubeNarrow (m : ℕ) (ρ : ℝ) : Convex ℝ (tubeNarrow m ρ) := by
  intro p hp p' hp' a b ha hb hab j
  have h1 := hp j
  have h2 := hp' j
  have hre : ((a • p + b • p').1 j).re = a * (p.1 j).re + b * (p'.1 j).re := by
    show ((a : ℝ) • p.1 j + (b : ℝ) • p'.1 j).re = _
    rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
  have him : (fun k ↦ ((a • p + b • p').2 j k).im) =
      fun k ↦ a * (p.2 j k).im + b * (p'.2 j k).im := by
    funext k
    show ((a : ℝ) • p.2 j k + (b : ℝ) • p'.2 j k).im = _
    rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul]
  show eucl (fun k ↦ ((a • p + b • p').2 j k).im) + ρ < ((a • p + b • p').1 j).re
  rw [hre, him]
  have h3 := eucl_combo_le ha hb (fun k ↦ (p.2 j k).im) (fun k ↦ (p'.2 j k).im)
  have hpos : 0 < a * ((p.1 j).re - (eucl (fun k ↦ (p.2 j k).im) + ρ)) +
      b * ((p'.1 j).re - (eucl (fun k ↦ (p'.2 j k).im) + ρ)) := by
    have hA : 0 ≤ a * ((p.1 j).re - (eucl (fun k ↦ (p.2 j k).im) + ρ)) :=
      mul_nonneg ha (by linarith)
    have hB : 0 ≤ b * ((p'.1 j).re - (eucl (fun k ↦ (p'.2 j k).im) + ρ)) :=
      mul_nonneg hb (by linarith)
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · have hb1 : 0 < b := by linarith
      have hB' := mul_pos hb1 (by linarith : 0 < (p'.1 j).re - (eucl (fun k ↦ (p'.2 j k).im) + ρ))
      linarith
    · have hA' := mul_pos ha0 (by linarith : 0 < (p.1 j).re - (eucl (fun k ↦ (p.2 j k).im) + ρ))
      linarith
  have hρ : ρ = a * ρ + b * ρ := by rw [← add_mul, hab, one_mul]
  nlinarith [h3, hpos, hρ]

/-- A point of the narrowed tube has a margin above `ρ` in every gap. -/
lemma exists_margin {m : ℕ} {ρ : ℝ} {p : TP m} (hp : p ∈ tubeNarrow m ρ) :
    ∃ g₀ : ℝ, ρ < g₀ ∧ ∀ j, eucl (fun k ↦ (p.2 j k).im) + g₀ ≤ (p.1 j).re := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℝ, s = insert (ρ + 1)
      (Finset.univ.image fun j : Fin m ↦ (p.1 j).re - eucl (fun k ↦ (p.2 j k).im)) := ⟨_, rfl⟩
  have hne : s.Nonempty := by
    rw [hs]
    exact Finset.insert_nonempty _ _
  refine ⟨s.min' hne, ?_, fun j ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro x hx
    rw [hs, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with hx | ⟨j, -, hx⟩
    · rw [hx]
      linarith
    · have h := hp j
      rw [← hx]
      linarith
  · have hmem : (p.1 j).re - eucl (fun k ↦ (p.2 j k).im) ∈ s := by
      rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have h : s.min' hne ≤ (p.1 j).re - eucl (fun k ↦ (p.2 j k).im) := Finset.min'_le s _ hmem
    linarith

lemma eucl_im_realPt {m : ℕ} (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) (j : Fin m) :
    eucl (fun k ↦ ((realPt t y).2 j k).im) = 0 := by
  have e : (fun k ↦ ((realPt t y).2 j k).im) = fun _ : Fin 3 ↦ (0 : ℝ) :=
    funext fun k ↦ Complex.ofReal_im (y j k)
  rw [e, eucl_zero_fun]

lemma realPt_mem_tubeNarrow {m : ℕ} {ρ : ℝ} {t : Fin m → ℝ} {y : Fin m → Fin 3 → ℝ} :
    realPt t y ∈ tubeNarrow m ρ ↔ ∀ j, ρ < t j := by
  constructor
  · intro hp j
    have h : eucl (fun k ↦ ((realPt t y).2 j k).im) + ρ < t j := hp j
    rw [eucl_im_realPt, zero_add] at h
    exact h
  · intro ht j
    show eucl (fun k ↦ ((realPt t y).2 j k).im) + ρ < t j
    rw [eucl_im_realPt, zero_add]
    exact ht j

/-- **THE IDENTITY ON THE NARROWED TUBE.**  Two functions differentiable over `ℂ` on the narrowed
tube that agree at its real points agree on it. -/
theorem eqOn_tubeNarrow {m : ℕ} {ρ : ℝ} {F G : TP m → ℂ}
    (hF : DifferentiableOn ℂ F (tubeNarrow m ρ)) (hG : DifferentiableOn ℂ G (tubeNarrow m ρ))
    (hreal : ∀ (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ), (∀ j, ρ < t j) →
      F (realPt t y) = G (realPt t y))
    {p : TP m} (hp : p ∈ tubeNarrow m ρ) : F p = G p := by
  obtain ⟨a, ha⟩ : ∃ a : TP m, a = realPt (fun j ↦ (p.1 j).re) (fun j k ↦ (p.2 j k).re) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : TP m, b = realPt (fun j ↦ (p.1 j).im) (fun j k ↦ (p.2 j k).im) :=
    ⟨_, rfl⟩
  have hab : a + Complex.I • b = p := by
    rw [ha, hb]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
    · show (((p.1 j).re : ℝ) : ℂ) + Complex.I * (((p.1 j).im : ℝ) : ℂ) = p.1 j
      rw [mul_comm]
      exact Complex.re_add_im (p.1 j)
    · show (((p.2 j k).re : ℝ) : ℂ) + Complex.I * (((p.2 j k).im : ℝ) : ℂ) = p.2 j k
      rw [mul_comm]
      exact Complex.re_add_im (p.2 j k)
  have hsub : ∀ s : ℝ, a - (s : ℂ) • b =
      realPt (fun j ↦ (p.1 j).re - s * (p.1 j).im) (fun j k ↦ (p.2 j k).re - s * (p.2 j k).im) := by
    intro s
    rw [ha, hb]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
    · show (((p.1 j).re : ℝ) : ℂ) - (s : ℂ) * (((p.1 j).im : ℝ) : ℂ) =
        (((p.1 j).re - s * (p.1 j).im : ℝ) : ℂ)
      rw [Complex.ofReal_sub, Complex.ofReal_mul]
    · show (((p.2 j k).re : ℝ) : ℂ) - (s : ℂ) * (((p.2 j k).im : ℝ) : ℂ) =
        (((p.2 j k).re - s * (p.2 j k).im : ℝ) : ℂ)
      rw [Complex.ofReal_sub, Complex.ofReal_mul]
  have haU : a ∈ tubeNarrow m ρ := by
    rw [ha, realPt_mem_tubeNarrow]
    intro j
    have h := hp j
    have h0 := eucl_nonneg (fun k ↦ (p.2 j k).im)
    linarith
  have habU : a + Complex.I • b ∈ tubeNarrow m ρ := by
    rw [hab]
    exact hp
  have key := eq_of_eq_on_real_line (isOpen_tubeNarrow m ρ) (convex_tubeNarrow m ρ) hF hG haU
    habU (fun s hs ↦ by
      rw [hsub s] at hs ⊢
      exact hreal _ _ (realPt_mem_tubeNarrow.mp hs))
  rw [hab] at key
  exact key

/-- A shift of a point with a margin keeps a margin. -/
lemma add_shiftPt_margin {m : ℕ} {p : TP m} {h : SpacetimeN (m + 1)} {g ε : ℝ} (hh : ‖h‖ ≤ ε)
    (j : Fin m) (hp : eucl (fun k ↦ (p.2 j k).im) + g ≤ (p.1 j).re) :
    eucl (fun k ↦ ((p + shiftPt h).2 j k).im) + (g - 2 * ε) ≤ ((p + shiftPt h).1 j).re := by
  have him : (fun k ↦ ((p + shiftPt h).2 j k).im) = fun k ↦ (p.2 j k).im := by
    funext k
    show (p.2 j k + ((gapY h j k : ℝ) : ℂ)).im = (p.2 j k).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  have hre : ((p + shiftPt h).1 j).re = (p.1 j).re + gapD h j := by
    show (p.1 j + ((gapD h j : ℝ) : ℂ)).re = (p.1 j).re + gapD h j
    rw [Complex.add_re, Complex.ofReal_re]
  rw [him, hre]
  have h1 := (abs_le.mp (abs_gapD_le hh j)).1
  linarith

lemma norm_add_shiftPt_le {m : ℕ} {p : TP m} {h : SpacetimeN (m + 1)} {ε : ℝ} (hh : ‖h‖ ≤ ε)
    (j : Fin m) : ‖(p + shiftPt h).1 j‖ ≤ ‖p.1 j‖ + 2 * ε := by
  have h1 : ‖(p + shiftPt h).1 j‖ ≤ ‖p.1 j‖ + ‖((gapD h j : ℝ) : ℂ)‖ := norm_add_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [abs_gapD_le hh j]

/-! ## Configurations with a least time difference -/

/-- A configuration whose consecutive time differences are at least `c ≥ 0` has every later time
at least `c` after every earlier one. -/
lemma time_sep {m : ℕ} (q : SpacetimeN (m + 1)) {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ j : Fin m, c ≤ gapD q j) :
    ∀ (b : ℕ) (hb : b < m + 1) (a : ℕ) (ha : a < b),
      c ≤ q ⟨b, hb⟩ 0 - q ⟨a, lt_trans ha hb⟩ 0
  | 0, _, a, ha => absurd ha (Nat.not_lt_zero a)
  | b + 1, hb, a, ha => by
    have hb' : b < m := Nat.lt_of_succ_lt_succ hb
    have hstep : c ≤ q ⟨b + 1, hb⟩ 0 - q ⟨b, Nat.lt_succ_of_lt hb'⟩ 0 := hq ⟨b, hb'⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
    · have ih : c ≤ q ⟨b, Nat.lt_succ_of_lt hb'⟩ 0 - q ⟨a, lt_trans ha hb⟩ 0 :=
        time_sep q hc hq b (Nat.lt_succ_of_lt hb') a hlt
      linarith
    · subst heq
      exact hstep

/-- Such a configuration has its points pairwise at distance `c`. -/
lemma sep_of_gapD {m : ℕ} (q : SpacetimeN (m + 1)) {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ j : Fin m, c ≤ gapD q j) (i j : Fin (m + 1)) (hij : i ≠ j) :
    c ^ 2 ≤ euclidNormSq4 (q i - q j) := by
  have key : ∀ a b : Fin (m + 1), a < b → c ^ 2 ≤ euclidNormSq4 (q a - q b) := by
    intro a b hab
    have h1 : c ≤ q b 0 - q a 0 := time_sep q hc hq b b.2 a hab
    have h2 : c ^ 2 ≤ ((q a - q b) 0) ^ 2 := by
      show c ^ 2 ≤ (q a 0 - q b 0) ^ 2
      nlinarith [mul_self_le_mul_self hc h1]
    have h3 : ((q a - q b) 0) ^ 2 ≤ euclidNormSq4 (q a - q b) :=
      Finset.single_le_sum (f := fun μ : Fin 4 ↦ ((q a - q b) μ) ^ 2)
        (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    exact h2.trans h3
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · have h4 := key j i h
    have e : q i - q j = -(q j - q i) := by abel
    rw [e, euclidNormSq4_neg']
    exact h4

/-- The configuration of the positions of the word with the gaps `t` and the translations `y`. -/
def wposCfg (s₀ : ℝ) {m : ℕ} (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) : SpacetimeN (m + 1) :=
  fun k ↦ wpos (2 * s₀) m t y k

lemma gapD_wposCfg (s₀ : ℝ) {m : ℕ} (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) (j : Fin m) :
    gapD (wposCfg s₀ t y) j = 2 * s₀ + t j := by
  have h := congrFun (wpos_succ_sub (2 * s₀) m t y j) 0
  have h2 : (timeVec (2 * s₀ + t j) + spaceVec (y j)) 0 = 2 * s₀ + t j := by
    show timeVec (2 * s₀ + t j) 0 + spaceVec (y j) 0 = 2 * s₀ + t j
    rw [timeVec_time, spaceVec_time, add_zero]
  exact h.trans h2

lemma gapT_wposCfg (s₀ : ℝ) {m : ℕ} (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) (j : Fin m) :
    gapT s₀ (wposCfg s₀ t y) j = t j := by
  have h := gapD_wposCfg s₀ t y j
  show gapD (wposCfg s₀ t y) j - 2 * s₀ = t j
  linarith

lemma gapY_wposCfg (s₀ : ℝ) {m : ℕ} (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) (j : Fin m) :
    gapY (wposCfg s₀ t y) j = y j := by
  funext i
  have h := congrFun (wpos_succ_sub (2 * s₀) m t y j) i.succ
  have h2 : (timeVec (2 * s₀ + t j) + spaceVec (y j)) i.succ = y j i := by
    show timeVec (2 * s₀ + t j) i.succ + spaceVec (y j) i.succ = y j i
    rw [timeVec_succ, spaceVec_succ, zero_add]
  exact h.trans h2

/-! ## The bumps of index `n` -/

/-- The radius of the bump of index `n` for the letters of length `2 s₀`. -/
def rad (s₀ : ℝ) (n : ℕ) : ℝ := min ((1 / 2 : ℝ) ^ n) (s₀ / 2)

lemma rad_pos {s₀ : ℝ} (hs₀ : 0 < s₀) (n : ℕ) : 0 < rad s₀ n :=
  lt_min (by positivity) (half_pos hs₀)

lemma two_rad_le (s₀ : ℝ) (n : ℕ) : 2 * rad s₀ n ≤ s₀ := by
  have h : rad s₀ n ≤ s₀ / 2 := min_le_right _ _
  linarith

lemma rad_le_pow (s₀ : ℝ) (n : ℕ) : rad s₀ n ≤ (1 / 2 : ℝ) ^ n := min_le_left _ _

/-- The product of the bumps of index `n` over the `m + 1` points. -/
def Pn {s₀ : ℝ} (hs₀ : 0 < s₀) (m n : ℕ) : SchwartzMap (SpacetimeN (m + 1)) ℂ :=
  prodBump (rad s₀ n) (rad_pos hs₀ n) (m + 1)

lemma integral_Pn {s₀ : ℝ} (hs₀ : 0 < s₀) (m n : ℕ) :
    ∫ h : SpacetimeN (m + 1), Pn hs₀ m n h = 1 := integral_prodBump _ _ _

lemma integral_norm_Pn {s₀ : ℝ} (hs₀ : 0 < s₀) (m n : ℕ) :
    ∫ h : SpacetimeN (m + 1), ‖Pn hs₀ m n h‖ = 1 := integral_norm_prodBump _ _ _

lemma abs_coord_lt_of_Pn {s₀ : ℝ} (hs₀ : 0 < s₀) {m n : ℕ} {h : SpacetimeN (m + 1)}
    (hh : Pn hs₀ m n h ≠ 0) (k : Fin (m + 1)) (μ : Fin 4) : |h k μ| < rad s₀ n := by
  refine abs_coord_lt_of_nbump_ne_zero (rad_pos hs₀ n) (fun h0 ↦ hh ?_) μ
  show prodBump (rad s₀ n) (rad_pos hs₀ n) (m + 1) h = 0
  rw [prodBump_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ k) h0

lemma norm_le_of_Pn {s₀ : ℝ} (hs₀ : 0 < s₀) {m n : ℕ} {h : SpacetimeN (m + 1)}
    (hh : Pn hs₀ m n h ≠ 0) : ‖h‖ ≤ rad s₀ n :=
  (pi_norm_le_iff_of_nonneg (rad_pos hs₀ n).le).mpr fun k ↦
    (pi_norm_le_iff_of_nonneg (rad_pos hs₀ n).le).mpr fun μ ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_coord_lt_of_Pn hs₀ hh k μ).le

lemma tsupport_Pn_subset {s₀ : ℝ} (hs₀ : 0 < s₀) (m n : ℕ) :
    tsupport (Pn hs₀ m n) ⊆ closedBall 0 (rad s₀ n) :=
  closure_minimal (fun h hh ↦ mem_closedBall_zero_iff.mpr (norm_le_of_Pn hs₀ hh))
    isClosed_closedBall

/-- The translate of a product of bumps at a configuration near separated centres is in a
shell. -/
lemma trS_Pn_mem_shell {s₀ : ℝ} (hs₀ : 0 < s₀) (m a b : ℕ) {q u : SpacetimeN (m + 1)} {δ : ℝ}
    (hδ : 0 < δ) (hq : ∀ i j : Fin (m + 1), i ≠ j → δ ^ 2 ≤ euclidNormSq4 (q i - q j))
    (hsmall : 8 * (rad s₀ a + rad s₀ b) ≤ δ) (hu : Pn hs₀ m a (u - q) ≠ 0) :
    trS u (Pn hs₀ m b) ∈ shellS (m + 1) (δ / 2) := by
  have ha := rad_pos hs₀ a
  have hb := rad_pos hs₀ b
  refine mem_shellS_of_near hδ (ε := 2 * (rad s₀ a + rad s₀ b)) (by linarith) (by linarith) hq
    fun x hx k ↦ ?_
  have h1 : euclidNormSq4 (x k - u k) < rad s₀ b ^ 2 :=
    near_of_trS_prodBump_ne_zero (rad_pos hs₀ b) hx k
  have h2 : euclidNormSq4 (u k - q k) < rad s₀ a ^ 2 :=
    lt_of_prodBump_ne_zero (rad_pos hs₀ a) (x := u - q) hu k
  have h3 := euclidNormSq4_le_two (x k - q k) (u k - q k)
  have e : x k - q k - (u k - q k) = x k - u k := by abel
  rw [e] at h3
  nlinarith [mul_pos ha hb, sq_nonneg (rad s₀ a), sq_nonneg (rad s₀ b)]

/-! ## The functions of the words of the bumps, and their averages -/

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- The function of the word of the bump of index `n`. -/
def Gn (hS : OffDiagOSHyp S) {s₀ : ℝ} (hs₀ : 0 < s₀) (m n : ℕ) : TP m → ℂ :=
  wordG hS (bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)) m

/-- The average of a function of the gaps against a weight on the configurations. -/
def tubeAvg {m : ℕ} (ω : SpacetimeN (m + 1) → ℂ) (G : TP m → ℂ) (p : TP m) : ℂ :=
  ∫ h : SpacetimeN (m + 1), ω h * G (p + shiftPt h)

/-- **ROWS E3 (a) AND E2 TOGETHER: THE TWO SUPERPOSITIONS OF THE FAMILY ARE ONE NUMBER.** -/
theorem superpos_comm (hS : OffDiagOSHyp S) {s₀ : ℝ} (hs₀ : 0 < s₀) (m n n' : ℕ)
    (q : SpacetimeN (m + 1))
    (hq : ∀ i j : Fin (m + 1), i ≠ j → (2 * s₀) ^ 2 ≤ euclidNormSq4 (q i - q j))
    (hsmall : 4 * (rad s₀ n + rad s₀ n') ≤ s₀) :
    ∫ u : SpacetimeN (m + 1), Pn hs₀ m n' (u - q) * svN S (m + 1) (trS u (Pn hs₀ m n)) =
      ∫ u : SpacetimeN (m + 1), Pn hs₀ m n (u - q) * svN S (m + 1) (trS u (Pn hs₀ m n')) := by
  have h2s : (0 : ℝ) < 2 * s₀ := by linarith
  have hA : Integrable (fun u : SpacetimeN (m + 1) ↦ Pn hs₀ m n' (u - q)) :=
    ((Pn hs₀ m n').integrable (μ := (volume : Measure (SpacetimeN (m + 1))))).comp_sub_right q
  have hB : Integrable (fun u : SpacetimeN (m + 1) ↦ Pn hs₀ m n (u - q)) :=
    ((Pn hs₀ m n).integrable (μ := (volume : Measure (SpacetimeN (m + 1))))).comp_sub_right q
  have h := integral_smul_trCls_comm (Pn hs₀ m n') (Pn hs₀ m n) q
  exact superposition_eq hS (m + 1) (half_pos h2s)
    (fun u : SpacetimeN (m + 1) ↦ Pn hs₀ m n' (u - q)) (fun u ↦ trS u (Pn hs₀ m n))
    (fun u : SpacetimeN (m + 1) ↦ Pn hs₀ m n (u - q)) (fun u ↦ trS u (Pn hs₀ m n'))
    (fun u hu ↦ trS_Pn_mem_shell hs₀ m n' n h2s hq (by linarith) hu)
    (fun u hu ↦ trS_Pn_mem_shell hs₀ m n n' h2s hq (by linarith) hu)
    (integrable_smul_trCls hA (Pn hs₀ m n)) (integrable_smul_trCls hB (Pn hs₀ m n')) h

section Laws

variable {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
  (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
    S n (offDiagO4N n R F) = S n F)

include ho4 in
theorem Gn_differentiableOn {s₀ : ℝ} (hs₀ : 0 < s₀) (m n : ℕ) :
    DifferentiableOn ℂ (Gn (hlaws.osHyp hC₀) hs₀ m n) (tubeSet m 3) :=
  wordG_differentiableOn hC₀ hlaws ho4 (half_pos hs₀) _ m

include ho4 in
/-- One bound on a box for the functions of the words of all the bumps. -/
theorem Gn_bound {s₀ : ℝ} (hs₀ : 0 < s₀) {g Z : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z) (m : ℕ) :
    ∃ M : ℝ, ∀ (n : ℕ) (p : TP m),
      (∀ j, ‖p.1 j‖ ≤ Z ∧ eucl (fun k ↦ (p.2 j k).im) + g ≤ (p.1 j).re) →
      ‖Gn (hlaws.osHyp hC₀) hs₀ m n p‖ ≤ M := by
  obtain ⟨M, hM⟩ := norm_wordG_le hC₀ hlaws ho4 (half_pos hs₀) hg hZ m
  exact ⟨M, fun n p hp ↦ hM _ (l1n_bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n))
    p hp⟩

variable (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
  (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)

include ho4 hreal in
/-- **AT THE REAL POINT OF THE GAPS OF `q` THE AVERAGE IS A SUPERPOSITION OF THE FAMILY.** -/
theorem tubeAvg_real {s₀ : ℝ} (hs₀ : 0 < s₀) (m n n' : ℕ) (q : SpacetimeN (m + 1))
    (hq : ∀ j, 2 * rad s₀ n' ≤ gapT s₀ q j) :
    tubeAvg (Pn hs₀ m n') (Gn (hlaws.osHyp hC₀) hs₀ m n) (realPt (gapT s₀ q) (gapY q)) =
      ∫ u : SpacetimeN (m + 1), Pn hs₀ m n' (u - q) * svN S (m + 1) (trS u (Pn hs₀ m n)) := by
  have h1 : ∀ h : SpacetimeN (m + 1),
      Pn hs₀ m n' h *
          Gn (hlaws.osHyp hC₀) hs₀ m n (realPt (gapT s₀ q) (gapY q) + shiftPt h) =
        Pn hs₀ m n' (q + h - q) * svN S (m + 1) (trS (q + h) (Pn hs₀ m n)) := by
    intro h
    rw [add_sub_cancel_left]
    by_cases h0 : Pn hs₀ m n' h = 0
    · rw [h0, zero_mul, zero_mul]
    · have hc := abs_coord_lt_of_Pn hs₀ h0
      have hpos : ∀ j, 0 < gapT s₀ (q + h) j := by
        intro j
        have c1 := abs_lt.mp (hc j.succ 0)
        have c2 := abs_lt.mp (hc j.castSucc 0)
        have h3 : -(2 * rad s₀ n') < gapD h j := by
          show -(2 * rad s₀ n') < h j.succ 0 - h j.castSucc 0
          linarith [c1.1, c2.2]
        rw [gapT_add]
        linarith [hq j]
      congr 1
      rw [← gapPt_add]
      exact (wordG_gap hC₀ hlaws ho4 hreal (rad_pos hs₀ n) (two_rad_le s₀ n) m (q + h)
        hpos).symm
  show ∫ h : SpacetimeN (m + 1),
      Pn hs₀ m n' h * Gn (hlaws.osHyp hC₀) hs₀ m n (realPt (gapT s₀ q) (gapY q) + shiftPt h) = _
  refine (integral_congr_ae (Eventually.of_forall h1)).trans ?_
  exact integral_add_left_eq_self
    (fun u : SpacetimeN (m + 1) ↦ Pn hs₀ m n' (u - q) * svN S (m + 1) (trS u (Pn hs₀ m n))) q

include ho4 hreal in
/-- **AT THE REAL POINTS FAR ENOUGH INSIDE THE TUBE THE TWO AVERAGES ARE ONE NUMBER.** -/
theorem tubeAvg_real_comm {s₀ : ℝ} (hs₀ : 0 < s₀) (m n n' : ℕ) {t : Fin m → ℝ}
    (y : Fin m → Fin 3 → ℝ) (ht : ∀ j, 2 * (rad s₀ n + rad s₀ n') ≤ t j)
    (hsmall : 4 * (rad s₀ n + rad s₀ n') ≤ s₀) :
    tubeAvg (Pn hs₀ m n') (Gn (hlaws.osHyp hC₀) hs₀ m n) (realPt t y) =
      tubeAvg (Pn hs₀ m n) (Gn (hlaws.osHyp hC₀) hs₀ m n') (realPt t y) := by
  have hr := rad_pos hs₀ n
  have hr' := rad_pos hs₀ n'
  have e : realPt t y =
      realPt (gapT s₀ (wposCfg s₀ t y)) (gapY (wposCfg s₀ t y)) := by
    congr 1
    · funext j
      exact (gapT_wposCfg s₀ t y j).symm
    · funext j
      exact (gapY_wposCfg s₀ t y j).symm
  have hA := tubeAvg_real hC₀ hlaws ho4 hreal hs₀ m n n' (wposCfg s₀ t y) (fun j ↦ by
    rw [gapT_wposCfg]
    linarith [ht j])
  have hB := tubeAvg_real hC₀ hlaws ho4 hreal hs₀ m n' n (wposCfg s₀ t y) (fun j ↦ by
    rw [gapT_wposCfg]
    linarith [ht j])
  rw [e, hA, hB]
  refine superpos_comm (hlaws.osHyp hC₀) hs₀ m n n' (wposCfg s₀ t y) (fun i j hij ↦ ?_) hsmall
  refine sep_of_gapD (wposCfg s₀ t y) (by linarith) (fun j ↦ ?_) i j hij
  rw [gapD_wposCfg]
  linarith [ht j]

include ho4 in
/-- **THE AVERAGE IS DIFFERENTIABLE OVER `ℂ` ON THE NARROWED TUBE.** -/
theorem tubeAvg_differentiableOn {s₀ : ℝ} (hs₀ : 0 < s₀) (m n n' : ℕ) {ρ : ℝ}
    (hρ : 4 * rad s₀ n' < ρ) :
    DifferentiableOn ℂ (tubeAvg (Pn hs₀ m n') (Gn (hlaws.osHyp hC₀) hs₀ m n))
      (tubeNarrow m ρ) := by
  have hr' := rad_pos hs₀ n'
  have hGd := Gn_differentiableOn hC₀ hlaws ho4 hs₀ m n
  refine differentiableOn_average (isOpen_tubeNarrow m ρ) hGd
    ((Pn hs₀ m n').integrable (μ := (volume : Measure (SpacetimeN (m + 1)))))
    (σ := shiftPt) (fun p hp h hh j ↦ ?_) (fun p hp ↦ ?_) (fun p₀ hp₀ ↦ ?_)
  · have h1 := add_shiftPt_margin (norm_le_of_Pn hs₀ hh) j (hp j).le
    linarith
  · refine (continuous_average_integrand (isOpen_tubeSet m 3) hGd.continuousOn
      (Pn hs₀ m n').continuous (continuous_shiftPt m) fun h hh j ↦ ?_).aestronglyMeasurable
    have hn : ‖h‖ ≤ rad s₀ n' := mem_closedBall_zero_iff.mp (tsupport_Pn_subset hs₀ m n' hh)
    have h1 := add_shiftPt_margin hn j (hp j).le
    linarith
  · obtain ⟨g₀, hg₀, hmarg⟩ := exists_margin hp₀
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (g₀ / 16) := ⟨_, rfl⟩
    have hg₀pos : 0 < g₀ := by linarith
    have hδ0 : 0 < δ := by
      rw [hδdef]
      exact lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := by
      rw [hδdef]
      exact min_le_left _ _
    have hδg : δ ≤ g₀ / 16 := by
      rw [hδdef]
      exact min_le_right _ _
    obtain ⟨M, hM⟩ := Gn_bound hC₀ hlaws ho4 hs₀
      (by linarith : (0 : ℝ) < g₀ / 2 - 2 * rad s₀ n')
      (by positivity : (0 : ℝ) ≤ ‖p₀.1‖ + 1 + 2 * rad s₀ n') m
    refine ⟨ball p₀ δ, ball_mem_nhds p₀ hδ0, M, fun p hp h hh ↦ hM n _ fun j ↦ ?_⟩
    have hbox := tube_box hmarg hδ1 (by push_cast; linarith) hδ0.le (mem_ball.mp hp) j
    have hn := norm_le_of_Pn hs₀ hh
    exact ⟨(norm_add_shiftPt_le hn j).trans (by linarith [hbox.1]),
      add_shiftPt_margin hn j hbox.2⟩

include ho4 hreal in
/-- **THE TWO AVERAGES ARE ONE FUNCTION ON THE NARROWED TUBE.** -/
theorem tubeAvg_eq {s₀ : ℝ} (hs₀ : 0 < s₀) (m n n' : ℕ)
    (hsmall : 4 * (rad s₀ n + rad s₀ n') ≤ s₀) {p : TP m}
    (hp : p ∈ tubeNarrow m (4 * (rad s₀ n + rad s₀ n'))) :
    tubeAvg (Pn hs₀ m n') (Gn (hlaws.osHyp hC₀) hs₀ m n) p =
      tubeAvg (Pn hs₀ m n) (Gn (hlaws.osHyp hC₀) hs₀ m n') p := by
  have hr := rad_pos hs₀ n
  have hr' := rad_pos hs₀ n'
  exact eqOn_tubeNarrow
    (tubeAvg_differentiableOn hC₀ hlaws ho4 hs₀ m n n' (by linarith))
    (tubeAvg_differentiableOn hC₀ hlaws ho4 hs₀ m n' n (by linarith))
    (fun t y ht ↦ tubeAvg_real_comm hC₀ hlaws ho4 hreal hs₀ m n n' y
      (fun j ↦ by linarith [ht j]) hsmall) hp

include ho4 in
/-- **AN AVERAGE IS NEAR THE FUNCTION** (row E5 under the integral). -/
theorem norm_tubeAvg_sub_le {s₀ : ℝ} (hs₀ : 0 < s₀) (m n n' : ℕ) {p : TP m} {ϱ M : ℝ}
    (hball : ball p ϱ ⊆ tubeSet m 3)
    (hM : ∀ q ∈ ball p ϱ, ‖Gn (hlaws.osHyp hC₀) hs₀ m n q‖ ≤ M)
    (hε : 2 * rad s₀ n' < ϱ) :
    ‖tubeAvg (Pn hs₀ m n') (Gn (hlaws.osHyp hC₀) hs₀ m n) p -
        Gn (hlaws.osHyp hC₀) hs₀ m n p‖ ≤ 2 * M / ϱ * (2 * rad s₀ n') := by
  have hr' := rad_pos hs₀ n'
  have hGd := Gn_differentiableOn hC₀ hlaws ho4 hs₀ m n
  have hd : DifferentiableOn ℂ (Gn (hlaws.osHyp hC₀) hs₀ m n) (ball p ϱ) := hGd.mono hball
  have hσ : ∀ h : SpacetimeN (m + 1), Pn hs₀ m n' h ≠ 0 → ‖shiftPt h‖ ≤ 2 * rad s₀ n' :=
    fun h hh ↦ norm_shiftPt_le hr'.le (norm_le_of_Pn hs₀ hh)
  have hmemb : ∀ h : SpacetimeN (m + 1), ‖h‖ ≤ rad s₀ n' → p + shiftPt h ∈ ball p ϱ := by
    intro h hh
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_le_of_lt (norm_shiftPt_le hr'.le hh) hε
  have hcont : Continuous (fun h : SpacetimeN (m + 1) ↦
      Pn hs₀ m n' h * Gn (hlaws.osHyp hC₀) hs₀ m n (p + shiftPt h)) :=
    continuous_average_integrand (isOpen_tubeSet m 3) hGd.continuousOn
      (Pn hs₀ m n').continuous (continuous_shiftPt m) fun h hh ↦
        hball (hmemb h (mem_closedBall_zero_iff.mp (tsupport_Pn_subset hs₀ m n' hh)))
  have hint : Integrable (fun h : SpacetimeN (m + 1) ↦
      Pn hs₀ m n' h • Gn (hlaws.osHyp hC₀) hs₀ m n (p + shiftPt h)) := by
    refine Integrable.mono'
      (((Pn hs₀ m n').integrable (μ := (volume : Measure (SpacetimeN (m + 1))))).norm.mul_const M)
      hcont.aestronglyMeasurable (Eventually.of_forall fun h ↦ ?_)
    show ‖Pn hs₀ m n' h * Gn (hlaws.osHyp hC₀) hs₀ m n (p + shiftPt h)‖ ≤ ‖Pn hs₀ m n' h‖ * M
    rw [norm_mul]
    by_cases h0 : Pn hs₀ m n' h = 0
    · simp only [h0, norm_zero, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left (hM _ (hmemb h (norm_le_of_Pn hs₀ h0))) (norm_nonneg _)
  exact norm_average_sub_le hd hM
    ((Pn hs₀ m n').integrable (μ := (volume : Measure (SpacetimeN (m + 1)))))
    (integral_Pn hs₀ m n') (integral_norm_Pn hs₀ m n') hσ (by linarith) hε hint

include ho4 hreal in
/-- **ROW E6 (i): THE FUNCTIONS OF THE WORDS OF TWO BUMPS ARE NEAR ONE ANOTHER**, around every
point of the tube, by the sum of the two radii. -/
theorem norm_Gn_sub_le {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) {p₀ : TP m} {g₀ : ℝ} (hg₀ : 0 < g₀)
    (hmarg : ∀ j, eucl (fun k ↦ (p₀.2 j k).im) + g₀ ≤ (p₀.1 j).re) :
    ∃ C : ℝ, ∀ n n' : ℕ, 16 * (rad s₀ n + rad s₀ n') ≤ min 1 (g₀ / 16) →
      4 * (rad s₀ n + rad s₀ n') ≤ s₀ → ∀ p ∈ ball p₀ (min 1 (g₀ / 16) / 2),
        ‖Gn (hlaws.osHyp hC₀) hs₀ m n p - Gn (hlaws.osHyp hC₀) hs₀ m n' p‖ ≤
          C * (rad s₀ n + rad s₀ n') := by
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (g₀ / 16) := ⟨_, rfl⟩
  rw [← hδdef]
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact min_le_left _ _
  have hδg : δ ≤ g₀ / 16 := by
    rw [hδdef]
    exact min_le_right _ _
  have hbox : ∀ p ∈ ball p₀ δ, ∀ j,
      ‖p.1 j‖ ≤ ‖p₀.1‖ + 1 ∧ eucl (fun k ↦ (p.2 j k).im) + g₀ / 2 ≤ (p.1 j).re :=
    fun p hp ↦ tube_box hmarg hδ1 (by push_cast; linarith) hδ0.le (mem_ball.mp hp)
  obtain ⟨M, hM⟩ := Gn_bound hC₀ hlaws ho4 hs₀ (half_pos hg₀)
    (by positivity : (0 : ℝ) ≤ ‖p₀.1‖ + 1) m
  refine ⟨8 * M / δ, fun n n' h16 hsmall p hp ↦ ?_⟩
  have hr := rad_pos hs₀ n
  have hr' := rad_pos hs₀ n'
  have hsubball : ball p (δ / 2) ⊆ ball p₀ δ := by
    intro q hq
    rw [mem_ball] at hq hp ⊢
    calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hq hp
      _ = δ := add_halves δ
  have htube : ball p (δ / 2) ⊆ tubeSet m 3 := fun q hq j ↦ by
    have h := (hbox q (hsubball hq) j).2
    linarith
  have hMb : ∀ k : ℕ, ∀ q ∈ ball p (δ / 2), ‖Gn (hlaws.osHyp hC₀) hs₀ m k q‖ ≤ M :=
    fun k q hq ↦ hM k q (hbox q (hsubball hq))
  have hpN : p ∈ tubeNarrow m (4 * (rad s₀ n + rad s₀ n')) := fun j ↦ by
    have h := (hbox p (ball_subset_ball (by linarith) hp) j).2
    linarith
  have heq := tubeAvg_eq hC₀ hlaws ho4 hreal hs₀ m n n' hsmall hpN
  have h1 := norm_tubeAvg_sub_le hC₀ hlaws ho4 hs₀ m n n' htube (hMb n) (by linarith)
  have h2 := norm_tubeAvg_sub_le hC₀ hlaws ho4 hs₀ m n' n htube (hMb n') (by linarith)
  rw [← heq] at h2
  have e4 : 2 * M / (δ / 2) = 4 * M / δ := by
    rw [div_div_eq_mul_div]
    ring
  rw [e4] at h1 h2
  have h3 : Gn (hlaws.osHyp hC₀) hs₀ m n p - Gn (hlaws.osHyp hC₀) hs₀ m n' p =
      (tubeAvg (Pn hs₀ m n') (Gn (hlaws.osHyp hC₀) hs₀ m n) p -
          Gn (hlaws.osHyp hC₀) hs₀ m n' p) -
        (tubeAvg (Pn hs₀ m n') (Gn (hlaws.osHyp hC₀) hs₀ m n) p -
          Gn (hlaws.osHyp hC₀) hs₀ m n p) := by ring
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  have e8 : 8 * M / δ * (rad s₀ n + rad s₀ n') =
      4 * M / δ * (2 * rad s₀ n) + 4 * M / δ * (2 * rad s₀ n') := by ring
  rw [e8]
  exact add_le_add h2 h1

end Laws

end

end Aperanton.OffDiagTimeGap

#print axioms Aperanton.OffDiagTimeGap.convex_tubeNarrow
#print axioms Aperanton.OffDiagTimeGap.eqOn_tubeNarrow
#print axioms Aperanton.OffDiagTimeGap.sep_of_gapD
#print axioms Aperanton.OffDiagTimeGap.superpos_comm
#print axioms Aperanton.OffDiagTimeGap.tubeAvg_real
#print axioms Aperanton.OffDiagTimeGap.tubeAvg_eq
#print axioms Aperanton.OffDiagTimeGap.norm_tubeAvg_sub_le
#print axioms Aperanton.OffDiagTimeGap.norm_Gn_sub_le

#print axioms Aperanton.OffDiagTimeGap.Gn_differentiableOn
#print axioms Aperanton.OffDiagTimeGap.Gn_bound
#print axioms Aperanton.OffDiagTimeGap.tubeAvg_real_comm
#print axioms Aperanton.OffDiagTimeGap.tubeAvg_differentiableOn
