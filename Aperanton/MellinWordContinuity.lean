/-
  Aperanton/MellinWordContinuity.lean -- IN A SYSTEM OF WORDS, THE CONTINUITY OF THE WORDS IN THE
  GAPS FOLLOWS FROM THE IDENTITY OF THE ADJOINT AND THE BOUND (row G11′ of the page's 50.13).

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 50.13 (staked
  alone, `fc796c77bf`, before any line of this file).  No datum, no family of a field theory and
  no lattice in this file.

  What is proved, for a system of words `S` (`MellinDoubling`).
   `WordSystem.inner_pre_pre`: with the law of the product of letters and the identity of the
      adjoint, `⟪vec (pre b X), vec (pre b Y)⟫ = ⟪vec X, vec (pre (mul (adj b) b) Y)⟫`.
   `WordSystem.norm_sq_pre_sub`: hence
      `‖vec (pre b X) − vec (pre b Y)‖² ≤ ‖vec X − vec Y‖ · (‖vec (pre c X)‖ + ‖vec (pre c Y)‖)`,
      `c = mul (adj b) b`.
   G11′  `WordSystem.continuousOn_vec_wg`: with a contraction semigroup continuous on each
      vector, the law of the shift, the law of the product of letters, the identity of the
      adjoint, and every word bounded over the gaps, `t ↦ vec (wg r a t)` is continuous on the
      open orthant, for every word.
   `WordSystem.Laws.of_bdd`: so the laws hold, their field `cont` included.

  NOT proved here: any statement about a family.  The four-dimensional continuum gap is not
  proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinDoubling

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

namespace WordSystem

/-- The inner product of two vectors with the same first letter. -/
lemma inner_pre_pre (S : WordSystem K Gen ι)
    (hmul : ∀ (a b : ι) (P : Gen), S.vec (S.pre (S.mul a b) P) = S.vec (S.pre a (S.pre b P)))
    (hA : S.AdjInner) (b : ι) (X Y : Gen) :
    inner ℂ (S.vec (S.pre b X)) (S.vec (S.pre b Y)) =
      inner ℂ (S.vec X) (S.vec (S.pre (S.mul (S.adj b) b) Y)) := by
  rw [hA b X (S.pre b Y), hmul (S.adj b) b Y]

/-- The difference of two vectors with the same first letter. -/
lemma norm_sq_pre_sub (S : WordSystem K Gen ι)
    (hmul : ∀ (a b : ι) (P : Gen), S.vec (S.pre (S.mul a b) P) = S.vec (S.pre a (S.pre b P)))
    (hA : S.AdjInner) (b : ι) (X Y : Gen) :
    ‖S.vec (S.pre b X) - S.vec (S.pre b Y)‖ ^ 2 ≤
      ‖S.vec X - S.vec Y‖ *
        (‖S.vec (S.pre (S.mul (S.adj b) b) X)‖ + ‖S.vec (S.pre (S.mul (S.adj b) b) Y)‖) := by
  have e : inner ℂ (S.vec (S.pre b X) - S.vec (S.pre b Y))
        (S.vec (S.pre b X) - S.vec (S.pre b Y)) =
      inner ℂ (S.vec X - S.vec Y)
        (S.vec (S.pre (S.mul (S.adj b) b) X) - S.vec (S.pre (S.mul (S.adj b) b) Y)) := by
    simp only [inner_sub_left, inner_sub_right]
    rw [S.inner_pre_pre hmul hA b X X, S.inner_pre_pre hmul hA b X Y,
      S.inner_pre_pre hmul hA b Y X, S.inner_pre_pre hmul hA b Y Y]
  have h1 : ‖S.vec (S.pre b X) - S.vec (S.pre b Y)‖ ^ 2 =
      RCLike.re (inner ℂ (S.vec (S.pre b X) - S.vec (S.pre b Y))
        (S.vec (S.pre b X) - S.vec (S.pre b Y))) :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h1, e]
  calc RCLike.re (inner ℂ (S.vec X - S.vec Y)
        (S.vec (S.pre (S.mul (S.adj b) b) X) - S.vec (S.pre (S.mul (S.adj b) b) Y)))
      ≤ ‖inner ℂ (S.vec X - S.vec Y)
        (S.vec (S.pre (S.mul (S.adj b) b) X) - S.vec (S.pre (S.mul (S.adj b) b) Y))‖ :=
        RCLike.re_le_norm _
    _ ≤ ‖S.vec X - S.vec Y‖ *
        ‖S.vec (S.pre (S.mul (S.adj b) b) X) - S.vec (S.pre (S.mul (S.adj b) b) Y)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖S.vec X - S.vec Y‖ *
        (‖S.vec (S.pre (S.mul (S.adj b) b) X)‖ + ‖S.vec (S.pre (S.mul (S.adj b) b) Y)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)

/-- **ROW G11′, CONTINUITY FROM THE BOUND**: in a system with a contraction semigroup continuous
on each vector, the law of the shift, the law of the product of letters, the identity of the
adjoint, and every word bounded over the gaps, every word is continuous in the gaps on the open
orthant. -/
theorem continuousOn_vec_wg (S : WordSystem K Gen ι) (hsemi : IsContrSemi S.T)
    (hshift : ∀ {t : ℝ}, 0 < t → ∀ P : Gen, S.vec (S.shift t P) = S.T t (S.vec P))
    (hmul : ∀ (a b : ι) (P : Gen), S.vec (S.pre (S.mul a b) P) = S.vec (S.pre a (S.pre b P)))
    (hA : S.AdjInner) (hB : S.Bdd) :
    ∀ (r : ℕ) (a : Fin (r + 1) → ι),
      ContinuousOn (fun t : Fin r → ℝ ↦ S.vec (S.wg r a t)) (orthant r)
  | 0, a => by
    have e : (fun t : Fin 0 → ℝ ↦ S.vec (S.wg 0 a t)) =
        fun _ : Fin 0 → ℝ ↦ S.vec (S.pre (a 0) S.base) := rfl
    rw [e]
    exact continuousOn_const
  | r + 1, a => by
    have ih := continuousOn_vec_wg S hsemi @hshift hmul hA hB r (Fin.tail a)
    have htail : Continuous (fun t : Fin (r + 1) → ℝ ↦ (Fin.tail t : Fin r → ℝ)) :=
      continuous_pi fun j ↦ continuous_apply j.succ
    have hw : ContinuousOn
        (fun t : Fin (r + 1) → ℝ ↦ S.vec (S.wg r (Fin.tail a) (Fin.tail t)))
        (orthant (r + 1)) :=
      ih.comp htail.continuousOn fun t ht ↦ tail_mem_orthant ht
    have hg : ContinuousOn
        (fun t : Fin (r + 1) → ℝ ↦
          ((t 0, S.vec (S.wg r (Fin.tail a) (Fin.tail t))) : ℝ × K))
        (orthant (r + 1)) :=
      ContinuousOn.prodMk (continuous_apply 0).continuousOn hw
    -- the vector under the first letter is continuous in the gaps
    have hX : ContinuousOn
        (fun t : Fin (r + 1) → ℝ ↦ S.T (t 0) (S.vec (S.wg r (Fin.tail a) (Fin.tail t))))
        (orthant (r + 1)) :=
      (continuousOn_semi hsemi).comp hg fun t ht ↦ ⟨ht 0, Set.mem_univ _⟩
    obtain ⟨C, hC⟩ := hB (r + 1) (Fin.cons (S.mul (S.adj (a 0)) (a 0)) (Fin.tail a))
    have hvX : ∀ t ∈ orthant (r + 1),
        S.vec (S.shift (t 0) (S.wg r (Fin.tail a) (Fin.tail t))) =
          S.T (t 0) (S.vec (S.wg r (Fin.tail a) (Fin.tail t))) :=
      fun t ht ↦ hshift (ht 0) _
    -- the estimate
    have hest : ∀ s ∈ orthant (r + 1), ∀ t ∈ orthant (r + 1),
        ‖S.vec (S.wg (r + 1) a s) - S.vec (S.wg (r + 1) a t)‖ ^ 2 ≤
          ‖S.T (s 0) (S.vec (S.wg r (Fin.tail a) (Fin.tail s))) -
            S.T (t 0) (S.vec (S.wg r (Fin.tail a) (Fin.tail t)))‖ * (C + C) := by
      intro s hs t ht
      have h := S.norm_sq_pre_sub hmul hA (a 0)
        (S.shift (s 0) (S.wg r (Fin.tail a) (Fin.tail s)))
        (S.shift (t 0) (S.wg r (Fin.tail a) (Fin.tail t)))
      rw [hvX s hs, hvX t ht] at h
      have hCs := hC s hs
      have hCt := hC t ht
      rw [wg_cons] at hCs hCt
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hCs hCt) (norm_nonneg _))
    intro t₀ ht₀
    have hX0 := hX t₀ ht₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at hX0 ⊢
    have hlim : Tendsto (fun s : Fin (r + 1) → ℝ ↦
        Real.sqrt (‖S.T (s 0) (S.vec (S.wg r (Fin.tail a) (Fin.tail s))) -
          S.T (t₀ 0) (S.vec (S.wg r (Fin.tail a) (Fin.tail t₀)))‖ * (C + C)))
        (𝓝[orthant (r + 1)] t₀) (𝓝 0) := by
      have h1 := hX0.mul_const (C + C)
      rw [zero_mul] at h1
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      exact h2
    refine squeeze_zero' (Filter.Eventually.of_forall fun s ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h := Real.sqrt_le_sqrt (hest s hs t₀ ht₀)
    rw [Real.sqrt_sq (norm_nonneg _)] at h
    exact h

/-- **THE LAWS, THEIR CONTINUITY INCLUDED**, from the semigroup, the law of the shift, the law of
the product of letters, the identity of the adjoint and the bound. -/
theorem Laws.of_bdd {S : WordSystem K Gen ι} (hsemi : IsContrSemi S.T)
    (hshift : ∀ {t : ℝ}, 0 < t → ∀ P : Gen, S.vec (S.shift t P) = S.T t (S.vec P))
    (hmul : ∀ (a b : ι) (P : Gen), S.vec (S.pre (S.mul a b) P) = S.vec (S.pre a (S.pre b P)))
    (hA : S.AdjInner) (hB : S.Bdd) : S.Laws :=
  ⟨hsemi, @hshift, hmul, S.continuousOn_vec_wg hsemi @hshift hmul hA hB⟩

end WordSystem

end

end Aperanton.MellinGap

#print axioms Aperanton.MellinGap.WordSystem.inner_pre_pre
#print axioms Aperanton.MellinGap.WordSystem.norm_sq_pre_sub
#print axioms Aperanton.MellinGap.WordSystem.continuousOn_vec_wg
#print axioms Aperanton.MellinGap.WordSystem.Laws.of_bdd
