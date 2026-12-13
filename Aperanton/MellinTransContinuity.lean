/-
  Aperanton/MellinTransContinuity.lean -- IN A SYSTEM OF WORDS WITH TRANSLATIONS, THE CONTINUITY OF
  A WORD IN THE TRANSLATIONS IN ITS GAPS FOLLOWS FROM THE LAWS OF THE TRANSLATIONS, THEIR STRONG
  CONTINUITY, THE IDENTITY OF THE ADJOINT AND THE BOUND.  So (O4) of the page's 51.3 is not a
  separate hypothesis.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 51.5, row U0
  (staked 2026-11-17 05:42 EST, before any line of this file).  No datum, no family of a field
  theory and no lattice in this file.

  What is proved, for a system of words `S` (`MellinDoubling`) with translations `V`, `τ`
  (`MellinTranslations`).
   `continuous_op_apply`: a family of operators that is continuous on each vector and does not
      raise the norm is continuous in the pair (parameter, vector).
   `WordSystem.vec_pre_congr`: a letter before a generator has a vector that depends on the
      generator through its vector alone (from `norm_sq_pre_sub` with a first factor zero).
   `WordSystem.norm_vec_wg_trl_le`: the bound of the growth holds for a word with translations in
      its gaps, with the constant of the word without them.
   `WordSystem.continuous_vec_wg_trl`: with the laws, the identity of the adjoint, the growth,
      the laws of the translations, `ord (τ y a) = ord a`, `nu (τ y a) ≤ nu a`, `y ↦ V y v`
      continuous and `‖V y v‖ ≤ ‖v‖`: for every word and every point `t` of the open orthant,
      `y ↦ vec (wg r (trl τ r a y) t)` is continuous.
   `WordSystem.TubeHyp.of_transLaws`: so (O1) to (O4) hold, their field `cont` included.

  The method is that of row G11′ (`MellinWordContinuity`): under the first letter the vector is
  `T (t 0) (V (y 0) x)`, continuous in `y`; the first letter is carried by
  `‖vec (pre b X) − vec (pre b Y)‖² ≤ ‖vec X − vec Y‖ (‖vec (pre c X)‖ + ‖vec (pre c Y)‖)`,
  `c = mul (adj b) b`, and the growth bounds the two norms uniformly in `y`.

  NOT proved here: any statement about a family; the cone (O5).  The four-dimensional continuum
  gap is not proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinAverages
public import Aperanton.MellinWordContinuity

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace Aperanton.MellinGap

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Gen ι : Type*}

/-- A family of operators that is continuous on each vector and does not raise the norm is
continuous in the pair (parameter, vector). -/
lemma continuous_op_apply {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    {V : (Fin d → ℝ) → K →L[ℂ] K} (hVc : ∀ v : K, Continuous (fun y : Fin d → ℝ ↦ V y v))
    (hVn : ∀ (y : Fin d → ℝ) (v : K), ‖V y v‖ ≤ ‖v‖) {u : Y → Fin d → ℝ} {x : Y → K}
    (hu : Continuous u) (hx : Continuous x) : Continuous (fun p : Y ↦ V (u p) (x p)) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  show Tendsto (fun p : Y ↦ V (u p) (x p)) (𝓝 p₀) (𝓝 (V (u p₀) (x p₀)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p : Y ↦ ‖x p - x p₀‖) (𝓝 p₀) (𝓝 0) := by
    have h := hx.tendsto p₀
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    exact h
  have h2 : Tendsto (fun p : Y ↦ ‖V (u p) (x p₀) - V (u p₀) (x p₀)‖) (𝓝 p₀) (𝓝 0) := by
    have hc : Continuous (fun p : Y ↦ V (u p) (x p₀)) := (hVc (x p₀)).comp hu
    have h := hc.tendsto p₀
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    exact h
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun p ↦ norm_nonneg _) (fun p ↦ ?_) h3
  show ‖V (u p) (x p) - V (u p₀) (x p₀)‖ ≤
    ‖x p - x p₀‖ + ‖V (u p) (x p₀) - V (u p₀) (x p₀)‖
  have e : V (u p) (x p) - V (u p₀) (x p₀) =
      V (u p) (x p - x p₀) + (V (u p) (x p₀) - V (u p₀) (x p₀)) := by
    rw [map_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hVn _ _) le_rfl)

namespace WordSystem

/-- **A LETTER BEFORE A GENERATOR DESCENDS TO THE VECTORS**: with the law of the product of letters
and the identity of the adjoint, the vector of `pre b X` depends on `X` through `vec X` alone. -/
lemma vec_pre_congr (S : WordSystem K Gen ι)
    (hmul : ∀ (a b : ι) (P : Gen), S.vec (S.pre (S.mul a b) P) = S.vec (S.pre a (S.pre b P)))
    (hA : S.AdjInner) (b : ι) {X Y : Gen} (h : S.vec X = S.vec Y) :
    S.vec (S.pre b X) = S.vec (S.pre b Y) := by
  have h1 := S.norm_sq_pre_sub hmul hA b X Y
  rw [h, sub_self, norm_zero, zero_mul] at h1
  have h3 : ‖S.vec (S.pre b X) - S.vec (S.pre b Y)‖ ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
  have h2 : ‖S.vec (S.pre b X) - S.vec (S.pre b Y)‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp h3
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

/-- The bound of the growth for a word with translations in its gaps, with the constant of the
word without them. -/
lemma norm_vec_wg_trl_le (S : WordSystem K Gen ι) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ}
    (hG : S.Growth ord nu c β) {d : ℕ} {τ : (Fin d → ℝ) → ι → ι}
    (hord : ∀ (y : Fin d → ℝ) (a : ι), ord (τ y a) = ord a)
    (hnu : ∀ (y : Fin d → ℝ) (a : ι), nu (τ y a) ≤ nu a) (r : ℕ) (a : Fin (r + 1) → ι)
    (y : Fin r → Fin d → ℝ) {t : Fin r → ℝ} (ht : t ∈ orthant r) :
    ‖S.vec (S.wg r (trl τ r a y) t)‖ ≤
      c * (∏ j, nu (a j)) * (((∑ j, ord (a j)).factorial : ℕ) : ℝ) ^ β := by
  have h := hG.bound r (trl τ r a y) t ht
  rw [sum_ord_trl hord r a y] at h
  refine h.trans ?_
  have hc0 : 0 ≤ c := by linarith [hG.one_le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prod_nu_trl_le hG.nu_nonneg hnu r a y) hc0)
    (pow_nonneg (Nat.cast_nonneg _) β)

/-- **THE CONTINUITY IN THE TRANSLATIONS, FROM THE BOUND**: in a system with the laws, the identity
of the adjoint, the growth, the laws of the translations, orders that do not move and sizes that
do not grow under the translations, and translations continuous on each vector that do not raise
the norm: every word is continuous in the translations in its gaps, at each point of the open
orthant of the gaps. -/
theorem continuous_vec_wg_trl (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β) {d : ℕ}
    {V : (Fin d → ℝ) → K →L[ℂ] K} {τ : (Fin d → ℝ) → ι → ι} (hV : S.TransLaws V τ)
    (hord : ∀ (y : Fin d → ℝ) (a : ι), ord (τ y a) = ord a)
    (hnu : ∀ (y : Fin d → ℝ) (a : ι), nu (τ y a) ≤ nu a)
    (hVc : ∀ v : K, Continuous (fun y : Fin d → ℝ ↦ V y v))
    (hVn : ∀ (y : Fin d → ℝ) (v : K), ‖V y v‖ ≤ ‖v‖) :
    ∀ (r : ℕ) (a : Fin (r + 1) → ι) (t : Fin r → ℝ), t ∈ orthant r →
      Continuous (fun y : Fin r → Fin d → ℝ ↦ S.vec (S.wg r (trl τ r a y) t))
  | 0, a, t, _ => by
    have e : (fun y : Fin 0 → Fin d → ℝ ↦ S.vec (S.wg 0 (trl τ 0 a y) t)) =
        fun _ : Fin 0 → Fin d → ℝ ↦ S.vec (S.wg 0 a t) := rfl
    rw [e]
    exact continuous_const
  | r + 1, a, t, ht => by
    have ih := continuous_vec_wg_trl S hL hA hG hV hord hnu hVc hVn r (Fin.tail a) (Fin.tail t)
      (tail_mem_orthant ht)
    have htail : Continuous
        (fun y : Fin (r + 1) → Fin d → ℝ ↦ (Fin.tail y : Fin r → Fin d → ℝ)) :=
      continuous_pi fun j ↦ continuous_apply j.succ
    have h0 : Continuous (fun y : Fin (r + 1) → Fin d → ℝ ↦ y 0) := continuous_apply 0
    -- the vector under the first letter is continuous in the translations
    have hX : Continuous (fun y : Fin (r + 1) → Fin d → ℝ ↦
        S.T (t 0) (V (y 0)
          (S.vec (S.wg r (trl τ r (Fin.tail a) (Fin.tail y)) (Fin.tail t))))) :=
      (S.T (t 0)).continuous.comp (continuous_op_apply hVc hVn h0 (ih.comp htail))
    -- the vector of the generator under the first letter
    have hvX : ∀ y : Fin (r + 1) → Fin d → ℝ,
        S.vec (S.shift (t 0)
          (S.wg r (fun j ↦ τ (y 0) (trl τ r (Fin.tail a) (Fin.tail y) j)) (Fin.tail t))) =
        S.T (t 0) (V (y 0)
          (S.vec (S.wg r (trl τ r (Fin.tail a) (Fin.tail y)) (Fin.tail t)))) := by
      intro y
      rw [hL.vec_shift (ht 0),
        S.vec_wg_tau hL hV (y 0) r (trl τ r (Fin.tail a) (Fin.tail y)) (Fin.tail t)
          (tail_mem_orthant ht)]
    -- the word with a first letter `b` and the tail of `a`
    have hW : ∀ (b : ι) (y : Fin (r + 1) → Fin d → ℝ),
        S.wg (r + 1) (trl τ (r + 1) (Fin.cons b (Fin.tail a)) y) t =
          S.pre b (S.shift (t 0)
            (S.wg r (fun j ↦ τ (y 0) (trl τ r (Fin.tail a) (Fin.tail y) j)) (Fin.tail t))) := by
      intro b y
      rw [trl_cons, wg_cons]
    have hWa : ∀ y : Fin (r + 1) → Fin d → ℝ,
        S.wg (r + 1) (trl τ (r + 1) a y) t =
          S.pre (a 0) (S.shift (t 0)
            (S.wg r (fun j ↦ τ (y 0) (trl τ r (Fin.tail a) (Fin.tail y) j)) (Fin.tail t))) := by
      intro y
      have h := hW (a 0) y
      rw [Fin.cons_self_tail] at h
      exact h
    -- the bound of the word that begins with the doubled letter, uniform in the translations
    have hCb : ∀ y : Fin (r + 1) → Fin d → ℝ,
        ‖S.vec (S.pre (S.mul (S.adj (a 0)) (a 0)) (S.shift (t 0)
          (S.wg r (fun j ↦ τ (y 0) (trl τ r (Fin.tail a) (Fin.tail y) j)) (Fin.tail t))))‖ ≤
          c * (∏ j, nu ((Fin.cons (S.mul (S.adj (a 0)) (a 0)) (Fin.tail a) :
              Fin (r + 1 + 1) → ι) j)) *
            (((∑ j, ord ((Fin.cons (S.mul (S.adj (a 0)) (a 0)) (Fin.tail a) :
              Fin (r + 1 + 1) → ι) j)).factorial : ℕ) : ℝ) ^ β := by
      intro y
      rw [← hW (S.mul (S.adj (a 0)) (a 0)) y]
      exact S.norm_vec_wg_trl_le hG hord hnu (r + 1)
        (Fin.cons (S.mul (S.adj (a 0)) (a 0)) (Fin.tail a)) y ht
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : Fin (r + 1) → Fin d → ℝ,
        ‖S.vec (S.pre (S.mul (S.adj (a 0)) (a 0)) (S.shift (t 0)
          (S.wg r (fun j ↦ τ (y 0) (trl τ r (Fin.tail a) (Fin.tail y) j)) (Fin.tail t))))‖ ≤
          C := ⟨_, hCb⟩
    -- the estimate
    have hest : ∀ y y₀ : Fin (r + 1) → Fin d → ℝ,
        ‖S.vec (S.wg (r + 1) (trl τ (r + 1) a y) t) -
            S.vec (S.wg (r + 1) (trl τ (r + 1) a y₀) t)‖ ^ 2 ≤
          ‖S.T (t 0) (V (y 0)
              (S.vec (S.wg r (trl τ r (Fin.tail a) (Fin.tail y)) (Fin.tail t)))) -
            S.T (t 0) (V (y₀ 0)
              (S.vec (S.wg r (trl τ r (Fin.tail a) (Fin.tail y₀)) (Fin.tail t))))‖ *
            (C + C) := by
      intro y y₀
      rw [hWa y, hWa y₀]
      have h := S.norm_sq_pre_sub hL.vec_mul hA (a 0)
        (S.shift (t 0)
          (S.wg r (fun j ↦ τ (y 0) (trl τ r (Fin.tail a) (Fin.tail y) j)) (Fin.tail t)))
        (S.shift (t 0)
          (S.wg r (fun j ↦ τ (y₀ 0) (trl τ r (Fin.tail a) (Fin.tail y₀) j)) (Fin.tail t)))
      rw [hvX y, hvX y₀] at h
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (hC y) (hC y₀)) (norm_nonneg _))
    rw [continuous_iff_continuousAt]
    intro y₀
    have hX0 := hX.tendsto y₀
    show Tendsto (fun y : Fin (r + 1) → Fin d → ℝ ↦
        S.vec (S.wg (r + 1) (trl τ (r + 1) a y) t)) (𝓝 y₀)
      (𝓝 (S.vec (S.wg (r + 1) (trl τ (r + 1) a y₀) t)))
    rw [tendsto_iff_norm_sub_tendsto_zero] at hX0 ⊢
    have hlim : Tendsto (fun y : Fin (r + 1) → Fin d → ℝ ↦
        Real.sqrt (‖S.T (t 0) (V (y 0)
              (S.vec (S.wg r (trl τ r (Fin.tail a) (Fin.tail y)) (Fin.tail t)))) -
            S.T (t 0) (V (y₀ 0)
              (S.vec (S.wg r (trl τ r (Fin.tail a) (Fin.tail y₀)) (Fin.tail t))))‖ *
            (C + C))) (𝓝 y₀) (𝓝 0) := by
      have h1 := hX0.mul_const (C + C)
      rw [zero_mul] at h1
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      exact h2
    refine squeeze_zero (fun y ↦ norm_nonneg _) (fun y ↦ ?_) hlim
    have h := Real.sqrt_le_sqrt (hest y y₀)
    rw [Real.sqrt_sq (norm_nonneg _)] at h
    exact h

/-- **(O1) TO (O4) FROM THE LAWS OF THE TRANSLATIONS**: the continuity in the translations, the
field `cont`, is derived. -/
theorem TubeHyp.of_transLaws {S : WordSystem K Gen ι} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ}
    {β : ℕ} {d : ℕ} {V : (Fin d → ℝ) → K →L[ℂ] K} {τ : (Fin d → ℝ) → ι → ι} {e : ι}
    (hL : S.Laws) (hA : S.AdjInner) (hsym : IsSymm S.T) (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) (hV : S.TransLaws V τ)
    (hunit : ∀ P : Gen, S.vec (S.pre e P) = S.vec P) (hord_unit : ord e = 0)
    (hnu_unit : nu e ≤ 1) (hord : ∀ (y : Fin d → ℝ) (a : ι), ord (τ y a) = ord a)
    (hnu : ∀ (y : Fin d → ℝ) (a : ι), nu (τ y a) ≤ nu a)
    (hVc : ∀ v : K, Continuous (fun y : Fin d → ℝ ↦ V y v))
    (hVn : ∀ (y : Fin d → ℝ) (v : K), ‖V y v‖ ≤ ‖v‖) : S.TubeHyp ord nu c β V τ e :=
  ⟨hL, hA, hsym, hG, hD, hV, hunit, hord_unit, hnu_unit, hord, hnu,
    S.continuous_vec_wg_trl hL hA hG hV hord hnu hVc hVn, hVc, hVn⟩

end WordSystem

end

end Aperanton.MellinGap

#print axioms Aperanton.MellinGap.continuous_op_apply
#print axioms Aperanton.MellinGap.WordSystem.vec_pre_congr
#print axioms Aperanton.MellinGap.WordSystem.norm_vec_wg_trl_le
#print axioms Aperanton.MellinGap.WordSystem.continuous_vec_wg_trl
#print axioms Aperanton.MellinGap.WordSystem.TubeHyp.of_transLaws
