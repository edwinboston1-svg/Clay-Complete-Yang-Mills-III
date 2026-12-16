/-
  Aperanton/MellinTranslations.lean -- THE TRANSLATIONS OF A SYSTEM OF WORDS: THE LETTERS OF A WORD
  WITH TRANSLATIONS IN ITS GAPS, THE COVARIANCE OF THE VECTOR AT COMPLEX GAPS, THE ADJOINT WITH TWO
  TAILS, AND THE CONTINUITY IN A PARAMETER.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51
  (staked alone, `d370e269ee`, before any line of this file was run), row T5 of 51.3, its first
  three clauses.  It is the third step of the node T of the wall W0.  No datum, no family of a
  field theory and no lattice in this file.

  `TransLaws S V τ`: `V y` commutes with the semigroup, fixes the vector of the base, and
  `vec (pre (τ y a) P') = V y (vec (pre a P))` whenever `vec P' = V y (vec P)`.
  `trl τ r a y`: the letters of the word `a` with the translations `y 0, …, y (r − 1)` in its
  gaps: the first letter is not moved, and the letters after the gap `j` are moved by `y j` and
  by the translations of the gaps before it.  It is defined by recursion, so no law of an action
  is asked of `τ`.

  What is proved.
   `inner_cw_cons₂`: the identity of the adjoint at complex gaps (T2) for two words with the same
       first letter and DIFFERENT tails.
   `continuous_cw_param`: if the letters depend on a parameter, with the sum of the orders fixed,
       the product of the sizes bounded, and the vector of the word continuous in the parameter
       at every real gap, then the vector at complex gaps is continuous in the parameter.
   T5  `vec_wg_tau`, `cw_tau`: `cw r (τ y ∘ a) ζ = V y (cw r a ζ)`.
       `cw_trl_cons_unit`: `cw (trl (e, a') y) ζ = melE T (ζ 0) (V (y 0) (cw (trl a' (tail y))
       (tail ζ)))`.
       `continuous_cw_trl`: `y ↦ cw r (trl a y) ζ` is continuous, and `norm_cw_trl_le`: it is
       bounded by the bound of the word without translations.

  Classical in its parts.  `W = 0`; the claim is the build.  NOT proved here: the averages and
  their doubling (the last clause of T5), the rows T6 to T10, any statement about a family.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinComplexSemigroup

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

/-! ## The identity of the adjoint with two tails -/

/-- The identity of the adjoint for two words with the same first letter, at real gaps. -/
lemma inner_wg_cons₂ (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner) {e : ι}
    (he : ∀ P : Gen, S.vec (S.pre e P) = S.vec P) (r : ℕ) (b : ι) (a₁ a₂ : Fin (r + 1) → ι)
    (t t' : Fin (r + 1) → ℝ) :
    inner ℂ (S.vec (S.wg (r + 1) (Fin.cons b a₁) t))
        (S.vec (S.wg (r + 1) (Fin.cons b a₂) t')) =
      inner ℂ (S.vec (S.wg (r + 1) (Fin.cons e a₁) t))
        (S.vec (S.wg (r + 1) (Fin.cons (S.mul (S.adj b) b) a₂) t')) := by
  rw [S.wg_cons r b a₁ t, S.wg_cons r b a₂ t', S.wg_cons r e a₁ t,
    S.wg_cons r (S.mul (S.adj b) b) a₂ t', hA b, he, hL.vec_mul]

/-- The identity of the adjoint at complex gaps, for two tails. -/
theorem inner_cw_cons₂ (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) {e : ι}
    (he : ∀ P : Gen, S.vec (S.pre e P) = S.vec P) (r : ℕ) (b : ι) (a₁ a₂ : Fin (r + 1) → ι)
    {ζ ζ' : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1)) (hζ' : ζ' ∈ halfN (r + 1)) :
    inner ℂ (S.cw (r + 1) (Fin.cons b a₁) ζ) (S.cw (r + 1) (Fin.cons b a₂) ζ') =
      inner ℂ (S.cw (r + 1) (Fin.cons e a₁) ζ)
        (S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a₂) ζ') := by
  have hd : ∀ (x : ι) (a' : Fin (r + 1) → ι) (u : K), DifferentiableOn ℂ
      (fun ξ : Fin (r + 1) → ℂ ↦ innerCLM u (S.cw (r + 1) (Fin.cons x a') ξ)) (halfN (r + 1)) :=
    fun x a' u ↦ (innerCLM u).differentiable.comp_differentiableOn
      (S.differentiableOn_cw hL hA hsym hG (r + 1) (Fin.cons x a'))
  have step1 : ∀ t ∈ orthant (r + 1), ∀ ξ ∈ halfN (r + 1),
      inner ℂ (S.vec (S.wg (r + 1) (Fin.cons b a₁) t)) (S.cw (r + 1) (Fin.cons b a₂) ξ) =
        inner ℂ (S.vec (S.wg (r + 1) (Fin.cons e a₁) t))
          (S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a₂) ξ) := by
    intro t ht ξ hξ
    have hEq := eqOn_halfN_of_eqOn_orthant
      (hd b a₂ (S.vec (S.wg (r + 1) (Fin.cons b a₁) t)))
      (hd (S.mul (S.adj b) b) a₂ (S.vec (S.wg (r + 1) (Fin.cons e a₁) t)))
      (fun t' ht' ↦ by
        show innerCLM _ (S.cw (r + 1) (Fin.cons b a₂) (fun j ↦ ((t' j : ℝ) : ℂ))) =
          innerCLM _ (S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a₂) (fun j ↦ ((t' j : ℝ) : ℂ)))
        rw [innerCLM_apply, innerCLM_apply, S.cw_ofReal hL hA hsym hG hD (r + 1) _ ht',
          S.cw_ofReal hL hA hsym hG hD (r + 1) _ ht']
        exact S.inner_wg_cons₂ hL hA he r b a₁ a₂ t t') hξ
    simpa only [innerCLM_apply] using hEq
  have hEq2 := eqOn_halfN_of_eqOn_orthant
    (hd b a₁ (S.cw (r + 1) (Fin.cons b a₂) ζ'))
    (hd e a₁ (S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a₂) ζ'))
    (fun t ht ↦ by
      show innerCLM _ (S.cw (r + 1) (Fin.cons b a₁) (fun j ↦ ((t j : ℝ) : ℂ))) =
        innerCLM _ (S.cw (r + 1) (Fin.cons e a₁) (fun j ↦ ((t j : ℝ) : ℂ)))
      rw [innerCLM_apply, innerCLM_apply, S.cw_ofReal hL hA hsym hG hD (r + 1) _ ht,
        S.cw_ofReal hL hA hsym hG hD (r + 1) _ ht, ← inner_conj_symm, step1 t ht ζ' hζ',
        inner_conj_symm]) hζ
  have h3 : inner ℂ (S.cw (r + 1) (Fin.cons b a₂) ζ') (S.cw (r + 1) (Fin.cons b a₁) ζ) =
      inner ℂ (S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a₂) ζ')
        (S.cw (r + 1) (Fin.cons e a₁) ζ) := by
    simpa only [innerCLM_apply] using hEq2
  rw [← inner_conj_symm, h3, inner_conj_symm]

/-! ## The continuity in a parameter -/

/-- The transform of a word is continuous in a parameter of its letters. -/
theorem continuous_phi_param (S : WordSystem K Gen ι) (hL : S.Laws) {ord : ι → ℕ} {nu : ι → ℝ}
    {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β) {Y : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] (r : ℕ) (A : Y → Fin (r + 1) → ι) {o : ℕ} {N : ℝ}
    (hord : ∀ y, ∑ j, ord (A y j) = o) (hnu : ∀ y, ∏ j, nu (A y j) ≤ N)
    (hcont : ∀ t ∈ orthant r, Continuous (fun y ↦ S.vec (S.wg r (A y) t))) (p : Fin r → ℝ) :
    Continuous (fun y ↦ S.Phi r (A y) p) := by
  have hc0 : 0 ≤ c := by linarith [hG.one_le]
  refine continuous_of_dominated
    (F := fun (y : Y) (t : Fin r → ℝ) ↦ kerN r p t • S.vec (S.wg r (A y) t))
    (bound := fun t ↦ ‖kerN r p t‖ * (c * N * ((o.factorial : ℕ) : ℝ) ^ β))
    (fun y ↦ (S.integrable_phi hL hG.bdd r (A y) p).aestronglyMeasurable)
    (fun y ↦ Eventually.of_forall fun t ↦ ?_)
    ((integrable_norm_kerN r p).mul_const _)
    (Eventually.of_forall fun t ↦ ?_)
  · by_cases ht : t ∈ orthant r
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 := hG.bound r (A y) t ht
      rw [hord y] at h1
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnu y) hc0) (by positivity)
    · rw [kerN_eq_zero p ht, zero_smul, norm_zero, norm_zero, zero_mul]
  · by_cases ht : t ∈ orthant r
    · exact (hcont t ht).const_smul _
    · have h0 : (fun y : Y ↦ kerN r p t • S.vec (S.wg r (A y) t)) = fun _ ↦ 0 := by
        funext y
        rw [kerN_eq_zero p ht, zero_smul]
      rw [h0]
      exact continuous_const

/-- The vector of a word at complex gaps is continuous in a parameter of its letters. -/
theorem continuous_cw_param (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] (r : ℕ)
    (A : Y → Fin (r + 1) → ι) {o : ℕ} {N : ℝ}
    (hord : ∀ y, ∑ j, ord (A y j) = o) (hnu : ∀ y, ∏ j, nu (A y j) ≤ N)
    (hcont : ∀ t ∈ orthant r, Continuous (fun y ↦ S.vec (S.wg r (A y) t)))
    {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) : Continuous (fun y ↦ S.cw r (A y) ζ) := by
  have hc0 : 0 ≤ c := by linarith [hG.one_le]
  have hζ0 : ∀ j, ζ j ≠ 0 := fun j ↦ Complex.ne_zero_of_re_pos (hζ j)
  have hδ : ∀ j, 0 < (ζ j).re / ‖ζ j‖ := fun j ↦ div_pos (hζ j) (norm_pos_iff.mpr (hζ0 j))
  have hB1 : 0 ≤ mellinBd c β r 1 o 0 := mellinBd_nonneg hc0 β r zero_le_one o
  have hprod : Integrable (fun p : Fin r → ℝ ↦
      ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + β * o * r) (p j))) :=
    Integrable.fintype_prod
      (f := fun (j : Fin r) (q : ℝ) ↦ ‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + β * o * r) q)
      (μ := fun _ ↦ volume) (fun j ↦ (integrable_expWt (hδ j) _).const_mul _)
  have hG' : Continuous (fun y ↦ S.contG r (A y) ζ) := by
    refine continuous_of_dominated
      (F := fun (y : Y) (p : Fin r → ℝ) ↦ invKerN r p ζ • S.Phi r (A y) p)
      (bound := fun p ↦ mellinBd c β r 1 o 0 * N *
        ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + β * o * r) (p j)))
      (fun y ↦ (S.integrable_invKerN_smul_phi hL hA hsym hG r (A y) hζ).aestronglyMeasurable)
      (fun y ↦ Eventually.of_forall fun p ↦ ?_)
      (hprod.const_mul _)
      (Eventually.of_forall fun p ↦
        (S.continuous_phi_param hL hG r A hord hnu hcont p).const_smul _)
    have h1 := S.norm_invKerN_smul_phi_le hL hA hsym hG r (A y) p hζ
    rw [hord y, mellinBd_mul] at h1
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnu y) hB1) ?_
    exact Finset.prod_nonneg fun j _ ↦
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (expWt_nonneg _ _ _)
  exact hG'.const_smul _

end WordSystem

/-! ## T5. The translations -/

/-- The laws of the translations of a system of words. -/
structure WordSystem.TransLaws (S : WordSystem K Gen ι) {d : ℕ}
    (V : (Fin d → ℝ) → K →L[ℂ] K) (τ : (Fin d → ℝ) → ι → ι) : Prop where
  comm : ∀ {t : ℝ}, 0 < t → ∀ (y : Fin d → ℝ) (v : K), S.T t (V y v) = V y (S.T t v)
  base : ∀ y : Fin d → ℝ, V y (S.vec S.base) = S.vec S.base
  pre : ∀ (y : Fin d → ℝ) (a : ι) (P P' : Gen), S.vec P' = V y (S.vec P) →
    S.vec (S.pre (τ y a) P') = V y (S.vec (S.pre a P))

/-- The letters of the word `a` with the translations `y` in its gaps. -/
def trl {d : ℕ} (τ : (Fin d → ℝ) → ι → ι) :
    (r : ℕ) → (Fin (r + 1) → ι) → (Fin r → Fin d → ℝ) → (Fin (r + 1) → ι)
  | 0, a, _ => a
  | r + 1, a, y => Fin.cons (a 0) (fun j ↦ τ (y 0) (trl τ r (Fin.tail a) (Fin.tail y) j))

lemma trl_cons {d : ℕ} (τ : (Fin d → ℝ) → ι → ι) (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι)
    (y : Fin (r + 1) → Fin d → ℝ) :
    trl τ (r + 1) (Fin.cons b a') y =
      Fin.cons b (fun j ↦ τ (y 0) (trl τ r a' (Fin.tail y) j)) := by
  have h : trl τ (r + 1) (Fin.cons b a') y =
      (Fin.cons ((Fin.cons b a' : Fin (r + 1 + 1) → ι) 0)
        (fun j : Fin (r + 1) ↦ τ (y 0)
          (trl τ r (Fin.tail (Fin.cons b a' : Fin (r + 1 + 1) → ι)) (Fin.tail y) j)) :
        Fin (r + 1 + 1) → ι) := rfl
  rw [h, Fin.cons_zero, Fin.tail_cons]

/-- The sum of the orders does not move under the translations. -/
lemma sum_ord_trl {d : ℕ} {τ : (Fin d → ℝ) → ι → ι} {ord : ι → ℕ}
    (hord : ∀ y a, ord (τ y a) = ord a) :
    ∀ (r : ℕ) (a : Fin (r + 1) → ι) (y : Fin r → Fin d → ℝ),
      ∑ j, ord (trl τ r a y j) = ∑ j, ord (a j)
  | 0, a, y => rfl
  | r + 1, a, y => by
    have ha : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    have h1 : ∑ j, ord (trl τ (r + 1) a y j) =
        ord (a 0) + ∑ j, ord (τ (y 0) (trl τ r (Fin.tail a) (Fin.tail y) j)) :=
      sum_cons_apply ord (a 0) _
    have h2 : ∑ j, ord (a j) = ord (a 0) + ∑ j, ord (Fin.tail a j) := by
      conv_lhs => rw [ha]
      exact sum_cons_apply ord (a 0) _
    rw [h1, h2]
    congr 1
    rw [← sum_ord_trl hord r (Fin.tail a) (Fin.tail y)]
    exact Finset.sum_congr rfl fun j _ ↦ hord _ _

/-- The product of the sizes does not grow under the translations. -/
lemma prod_nu_trl_le {d : ℕ} {τ : (Fin d → ℝ) → ι → ι} {nu : ι → ℝ}
    (hnu0 : ∀ a, 0 ≤ nu a) (hnu : ∀ y a, nu (τ y a) ≤ nu a) :
    ∀ (r : ℕ) (a : Fin (r + 1) → ι) (y : Fin r → Fin d → ℝ),
      ∏ j, nu (trl τ r a y j) ≤ ∏ j, nu (a j)
  | 0, a, y => le_rfl
  | r + 1, a, y => by
    have ha : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    have h1 : ∏ j, nu (trl τ (r + 1) a y j) =
        nu (a 0) * ∏ j, nu (τ (y 0) (trl τ r (Fin.tail a) (Fin.tail y) j)) :=
      prod_cons_apply nu (a 0) _
    have h2 : ∏ j, nu (a j) = nu (a 0) * ∏ j, nu (Fin.tail a j) := by
      conv_lhs => rw [ha]
      exact prod_cons_apply nu (a 0) _
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (hnu0 _)
    refine le_trans ?_ (prod_nu_trl_le hnu0 hnu r (Fin.tail a) (Fin.tail y))
    exact Finset.prod_le_prod₀ (fun j _ ↦ hnu0 _) fun j _ ↦ hnu _ _

namespace WordSystem

/-- The vector of a word all of whose letters are moved by `y` is `V y` of the vector of the
word, at real gaps. -/
lemma vec_wg_tau (S : WordSystem K Gen ι) (hL : S.Laws) {d : ℕ}
    {V : (Fin d → ℝ) → K →L[ℂ] K} {τ : (Fin d → ℝ) → ι → ι} (hV : S.TransLaws V τ)
    (y : Fin d → ℝ) :
    ∀ (r : ℕ) (a : Fin (r + 1) → ι) (t : Fin r → ℝ), t ∈ orthant r →
      S.vec (S.wg r (fun j ↦ τ y (a j)) t) = V y (S.vec (S.wg r a t))
  | 0, a, t, _ => by
    show S.vec (S.pre (τ y (a 0)) S.base) = V y (S.vec (S.pre (a 0) S.base))
    exact hV.pre y (a 0) S.base S.base (hV.base y).symm
  | r + 1, a, t, ht => by
    show S.vec (S.pre (τ y (a 0))
        (S.shift (t 0) (S.wg r (fun j ↦ τ y (Fin.tail a j)) (Fin.tail t)))) =
      V y (S.vec (S.pre (a 0) (S.shift (t 0) (S.wg r (Fin.tail a) (Fin.tail t)))))
    refine hV.pre y (a 0) _ _ ?_
    rw [hL.vec_shift (ht 0), hL.vec_shift (ht 0),
      vec_wg_tau S hL hV y r (Fin.tail a) (Fin.tail t) (tail_mem_orthant ht), hV.comm (ht 0)]

/-- **T5.** The vector at complex gaps of a word all of whose letters are moved by `y`. -/
theorem cw_tau (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) {d : ℕ}
    {V : (Fin d → ℝ) → K →L[ℂ] K} {τ : (Fin d → ℝ) → ι → ι} (hV : S.TransLaws V τ)
    (y : Fin d → ℝ) (r : ℕ) (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) :
    S.cw r (fun j ↦ τ y (a j)) ζ = V y (S.cw r a ζ) := by
  refine eqOn_halfN_of_eqOn_orthant
    (S.differentiableOn_cw hL hA hsym hG r (fun j ↦ τ y (a j)))
    ((V y).differentiable.comp_differentiableOn (S.differentiableOn_cw hL hA hsym hG r a))
    (fun t ht ↦ ?_) hζ
  show S.cw r (fun j ↦ τ y (a j)) (fun j ↦ ((t j : ℝ) : ℂ)) =
    V y (S.cw r a (fun j ↦ ((t j : ℝ) : ℂ)))
  rw [S.cw_ofReal hL hA hsym hG hD r _ ht, S.cw_ofReal hL hA hsym hG hD r a ht]
  exact S.vec_wg_tau hL hV y r a t ht

/-- **T5.** The word that begins with the unit letter, with translations in its gaps. -/
theorem cw_trl_cons_unit (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) {d : ℕ}
    {V : (Fin d → ℝ) → K →L[ℂ] K} {τ : (Fin d → ℝ) → ι → ι} (hV : S.TransLaws V τ) {e : ι}
    (he : ∀ P : Gen, S.vec (S.pre e P) = S.vec P) (r : ℕ) (a' : Fin (r + 1) → ι)
    (y : Fin (r + 1) → Fin d → ℝ) {ζ : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1)) :
    S.cw (r + 1) (trl τ (r + 1) (Fin.cons e a') y) ζ =
      melE S.T (ζ 0) (V (y 0) (S.cw r (trl τ r a' (Fin.tail y)) (Fin.tail ζ))) := by
  rw [trl_cons, S.cw_cons_unit hL hA hsym hG hD he r _ hζ,
    S.cw_tau hL hA hsym hG hD hV (y 0) r (trl τ r a' (Fin.tail y)) (tail_mem_halfN hζ)]

/-- **T5.** The vector at complex gaps is continuous in the translations. -/
theorem continuous_cw_trl (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    {d : ℕ} {τ : (Fin d → ℝ) → ι → ι} (hord : ∀ y a, ord (τ y a) = ord a)
    (hnu : ∀ y a, nu (τ y a) ≤ nu a) (r : ℕ) (a : Fin (r + 1) → ι)
    (hcont : ∀ t ∈ orthant r,
      Continuous (fun y : Fin r → Fin d → ℝ ↦ S.vec (S.wg r (trl τ r a y) t)))
    {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) :
    Continuous (fun y : Fin r → Fin d → ℝ ↦ S.cw r (trl τ r a y) ζ) :=
  S.continuous_cw_param hL hA hsym hG r (fun y ↦ trl τ r a y)
    (fun y ↦ sum_ord_trl hord r a y) (fun y ↦ prod_nu_trl_le hG.nu_nonneg hnu r a y) hcont hζ

/-- **T5.** The bound of the vector at complex gaps does not depend on the translations. -/
theorem norm_cw_trl_le (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    {d : ℕ} {τ : (Fin d → ℝ) → ι → ι} (hord : ∀ y a, ord (τ y a) = ord a)
    (hnu : ∀ y a, nu (τ y a) ≤ nu a) (r : ℕ) (a : Fin (r + 1) → ι) (y : Fin r → Fin d → ℝ)
    {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) :
    ‖S.cw r (trl τ r a y) ζ‖ ≤ (∏ j, Real.exp (ζ j).re) *
      (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
        ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2))) := by
  have h1 := S.norm_cw_le hL hA hsym hG r (trl τ r a y) hζ
  rw [sum_ord_trl hord r a y] at h1
  refine h1.trans ?_
  have hc0 : 0 ≤ c := by linarith [hG.one_le]
  have hK : 0 ≤ contK c β r (∑ j, ord (a j)) := by
    unfold contK
    exact mul_nonneg (mellinBd_nonneg hc0 β r zero_le_one _) (by positivity)
  have hP : 0 ≤ ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2)) :=
    Finset.prod_nonneg fun j _ ↦
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
        (pow_nonneg (div_nonneg (norm_nonneg _) (hζ j).le) _)
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prod_nu_trl_le hG.nu_nonneg hnu r a y) hK) hP

end WordSystem

end

end Aperanton.MellinGap
