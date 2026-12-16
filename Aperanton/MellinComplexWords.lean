/-
  Aperanton/MellinComplexWords.lean -- THE VECTOR OF A WORD AT COMPLEX GAPS: THE IDENTITY ON THE
  PRODUCT OF HALF-PLANES, THE IDENTITY OF THE ADJOINT AT COMPLEX GAPS, AND THE DOUBLING THERE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51
  (staked alone, `d370e269ee`, before any line of this file was run), rows T1, T2 and T3 of 51.3.  It is the
  first step of the node T of the wall W0: the letters between the complex translations.  No
  datum, no family of a field theory and no lattice in this file.

  `cw r a ζ = e^{Σ ζ_j} • contG r a ζ`: the vector of the word of the letters `a` at the complex
  gaps `ζ`.  At the real points it is `vec (wg r a t)`.

  What is proved.
   T1  `eqOn_halfN_of_eqOn_orthant`: two functions differentiable over `ℂ` on `halfN r`, with
       values in a complete space, that agree at the points with real positive coordinates agree
       on `halfN r`.  Its ground: `eq_of_eq_ofReal_pos` (one variable), and the induction on the
       number of coordinates that are not real (`hyb`).
   T2  `WordSystem.inner_cw_cons`: for a unit letter `e` (`vec (pre e P) = vec P`),
       `⟪cw (b, a') ζ, cw (b, a') ζ'⟫ = ⟪cw (e, a') ζ, cw (mul (adj b) b, a') ζ'⟫` for
       `ζ, ζ' ∈ halfN (r + 1)`.  At the real points it is the identity of the adjoint and the law
       of `mul` (`inner_wg_cons`); T1 is applied twice, each time in the variable of the linear
       slot.
   T3  `WordSystem.cw_doubling`: `‖cw (b, a') ζ‖² ≤ ‖cw (e, a') ζ‖ · ‖cw (mul (adj b) b, a') ζ‖`;
       `WordSystem.cw_doubling_iter`: `‖cw (b, a') ζ‖^{2ⁿ} ≤ ‖cw (e, a') ζ‖^{2ⁿ − 1} ·
       ‖cw (b_n, a') ζ‖`, `b_n = doubled b n`.

  Classical in its parts (the identity theorem; the inequality `‖A x‖² ≤ ‖x‖ ‖A♯A x‖`).  `W = 0`;
  the claim is the build.  The route was derived at this desk on 2026-11-17; its place in the
  literature was not swept, and nothing is claimed new.  NOT proved here: the rows T4 to T10 of
  51.3, any statement about a family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinContinuation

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

/-! ## T1. The identity on the product of half-planes -/

/-- The reals `1 + 1/(n + 1)`, as complex numbers, tend to `1` and are never `1`. -/
lemma tendsto_one_add_inv_nhdsNE :
    Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
  · have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h
    have h2 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 (1 : ℝ)) (𝓝 (((1 : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.tendsto 1
    rw [Complex.ofReal_one] at h2
    exact h2.comp h
  · show (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ)
    rw [Set.mem_compl_singleton_iff]
    intro h
    have h' : ((1 : ℝ) + 1 / ((n : ℝ) + 1)) = 1 := by exact_mod_cast h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Two functions differentiable on the open right half-plane that agree on the positive reals
agree on the half-plane. -/
theorem eq_of_eq_ofReal_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {F G : ℂ → X} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hG : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (h : ∀ t : ℝ, 0 < t → F (t : ℂ) = G (t : ℂ)) {z : ℂ} (hz : 0 < z.re) : F z = G z := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    show (0 : ℝ) < (1 : ℂ).re
    rw [Complex.one_re]
    exact one_pos
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z :=
    tendsto_one_add_inv_nhdsNE.frequently
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦ h _ (by positivity)))
  exact (hF.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hU) hconn h1
    hfreq hz

/-- The point whose coordinates below `k` are those of `ζ` and whose other coordinates are the
real numbers `t`. -/
def hyb {r : ℕ} (k : ℕ) (ζ : Fin r → ℂ) (t : Fin r → ℝ) : Fin r → ℂ :=
  fun j ↦ if (j : ℕ) < k then ζ j else ((t j : ℝ) : ℂ)

lemma hyb_zero {r : ℕ} (ζ : Fin r → ℂ) (t : Fin r → ℝ) :
    hyb 0 ζ t = fun j ↦ ((t j : ℝ) : ℂ) := by
  funext j
  show (if (j : ℕ) < 0 then ζ j else ((t j : ℝ) : ℂ)) = ((t j : ℝ) : ℂ)
  rw [ite_eq_right (Nat.not_lt_zero _)]

lemma hyb_of_le {r k : ℕ} (hk : r ≤ k) (ζ : Fin r → ℂ) (t : Fin r → ℝ) : hyb k ζ t = ζ := by
  funext j
  show (if (j : ℕ) < k then ζ j else ((t j : ℝ) : ℂ)) = ζ j
  rw [ite_eq_left (lt_of_lt_of_le j.isLt hk)]

lemma hyb_mem_halfN {r : ℕ} (k : ℕ) {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) {t : Fin r → ℝ}
    (ht : t ∈ orthant r) : hyb k ζ t ∈ halfN r := by
  intro j
  show 0 < (if (j : ℕ) < k then ζ j else ((t j : ℝ) : ℂ)).re
  by_cases h : (j : ℕ) < k
  · rw [ite_eq_left h]
    exact hζ j
  · rw [ite_eq_right h, Complex.ofReal_re]
    exact ht j

/-- One more coordinate of `ζ`: an update of the hybrid point. -/
lemma hyb_succ {r k : ℕ} (hk : k < r) (ζ : Fin r → ℂ) (t : Fin r → ℝ) :
    hyb (k + 1) ζ t = Function.update (hyb k ζ t) ⟨k, hk⟩ (ζ ⟨k, hk⟩) := by
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · rw [hj, Function.update_self]
    show (if ((⟨k, hk⟩ : Fin r) : ℕ) < k + 1 then ζ ⟨k, hk⟩ else ((t ⟨k, hk⟩ : ℝ) : ℂ)) = ζ ⟨k, hk⟩
    rw [ite_eq_left (Nat.lt_succ_self k)]
  · rw [Function.update_of_ne hj]
    have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
    show (if (j : ℕ) < k + 1 then ζ j else ((t j : ℝ) : ℂ)) =
      (if (j : ℕ) < k then ζ j else ((t j : ℝ) : ℂ))
    by_cases h : (j : ℕ) < k
    · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]
    · have h' : ¬ (j : ℕ) < k + 1 := by omega
      rw [ite_eq_right h, ite_eq_right h']

/-- A real number at the coordinate `k` of the hybrid point is a change of `t`. -/
lemma update_hyb_ofReal {r k : ℕ} (hk : k < r) (ζ : Fin r → ℂ) (t : Fin r → ℝ) (s : ℝ) :
    Function.update (hyb k ζ t) ⟨k, hk⟩ ((s : ℝ) : ℂ) =
      hyb k ζ (Function.update t ⟨k, hk⟩ s) := by
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · rw [hj, Function.update_self]
    show ((s : ℝ) : ℂ) = (if ((⟨k, hk⟩ : Fin r) : ℕ) < k then ζ ⟨k, hk⟩ else
      ((Function.update t ⟨k, hk⟩ s ⟨k, hk⟩ : ℝ) : ℂ))
    rw [ite_eq_right (lt_irrefl k), Function.update_self]
  · rw [Function.update_of_ne hj]
    show (if (j : ℕ) < k then ζ j else ((t j : ℝ) : ℂ)) =
      (if (j : ℕ) < k then ζ j else ((Function.update t ⟨k, hk⟩ s j : ℝ) : ℂ))
    rw [Function.update_of_ne hj]

lemma update_mem_orthant {r : ℕ} {t : Fin r → ℝ} (ht : t ∈ orthant r) (j₀ : Fin r) {s : ℝ}
    (hs : 0 < s) : Function.update t j₀ s ∈ orthant r := by
  intro j
  by_cases hj : j = j₀
  · rw [hj, Function.update_self]
    exact hs
  · rw [Function.update_of_ne hj]
    exact ht j

/-- **T1.** Two functions differentiable over `ℂ` on the product of right half-planes that agree
at the points with real positive coordinates agree on the product. -/
theorem eqOn_halfN_of_eqOn_orthant {r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {f g : (Fin r → ℂ) → X} (hf : DifferentiableOn ℂ f (halfN r))
    (hg : DifferentiableOn ℂ g (halfN r))
    (h : ∀ t ∈ orthant r, f (fun j ↦ ((t j : ℝ) : ℂ)) = g (fun j ↦ ((t j : ℝ) : ℂ))) :
    Set.EqOn f g (halfN r) := by
  intro ζ hζ
  have key : ∀ k : ℕ, k ≤ r → ∀ t ∈ orthant r, f (hyb k ζ t) = g (hyb k ζ t) := by
    intro k
    induction k with
    | zero =>
      intro _ t ht
      rw [hyb_zero]
      exact h t ht
    | succ k ih =>
      intro hk t ht
      have hk' : k < r := hk
      have ih' := ih hk'.le
      have hmaps : ∀ z : ℂ, 0 < z.re → Function.update (hyb k ζ t) ⟨k, hk'⟩ z ∈ halfN r := by
        intro z hz j
        by_cases hj : j = ⟨k, hk'⟩
        · rw [hj, Function.update_self]
          exact hz
        · rw [Function.update_of_ne hj]
          exact hyb_mem_halfN k hζ ht j
      have hupd : Differentiable ℂ (fun z : ℂ ↦ Function.update (hyb k ζ t) ⟨k, hk'⟩ z) :=
        fun z ↦ (hasFDerivAt_update (𝕜 := ℂ) (hyb k ζ t) z).differentiableAt
      have hF : DifferentiableOn ℂ (fun z : ℂ ↦ f (Function.update (hyb k ζ t) ⟨k, hk'⟩ z))
          {z : ℂ | 0 < z.re} :=
        hf.comp hupd.differentiableOn (fun z hz ↦ hmaps z hz)
      have hG : DifferentiableOn ℂ (fun z : ℂ ↦ g (Function.update (hyb k ζ t) ⟨k, hk'⟩ z))
          {z : ℂ | 0 < z.re} :=
        hg.comp hupd.differentiableOn (fun z hz ↦ hmaps z hz)
      have hreal : ∀ s : ℝ, 0 < s →
          f (Function.update (hyb k ζ t) ⟨k, hk'⟩ ((s : ℝ) : ℂ)) =
            g (Function.update (hyb k ζ t) ⟨k, hk'⟩ ((s : ℝ) : ℂ)) := by
        intro s hs
        rw [update_hyb_ofReal hk' ζ t s]
        exact ih' _ (update_mem_orthant ht _ hs)
      have hfin := eq_of_eq_ofReal_pos hF hG hreal (hζ ⟨k, hk'⟩)
      rw [hyb_succ hk' ζ t]
      exact hfin
  have hfin := key r le_rfl (fun _ ↦ 1) (fun _ ↦ one_pos)
  rwa [hyb_of_le le_rfl] at hfin

end

end Aperanton.MellinGap

namespace Aperanton.MellinGap

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Gen ι : Type*}

namespace WordSystem

/-! ## The vector of a word at complex gaps -/

/-- The vector of the word of the letters `a` at the complex gaps `ζ`. -/
def cw (S : WordSystem K Gen ι) (r : ℕ) (a : Fin (r + 1) → ι) (ζ : Fin r → ℂ) : K :=
  Complex.exp (∑ j, ζ j) • S.contG r a ζ

theorem differentiableOn_cw (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (r : ℕ) (a : Fin (r + 1) → ι) :
    DifferentiableOn ℂ (fun ζ : Fin r → ℂ ↦ S.cw r a ζ) (halfN r) := by
  have h1 : Differentiable ℂ (fun ζ : Fin r → ℂ ↦ Complex.exp (∑ j, ζ j)) := by fun_prop
  exact h1.differentiableOn.smul (S.differentiableOn_contG hL hA hsym hG r a)

/-- At the real points the vector at complex gaps is the vector of the word. -/
theorem cw_ofReal (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) (r : ℕ) (a : Fin (r + 1) → ι)
    {t : Fin r → ℝ} (ht : t ∈ orthant r) :
    S.cw r a (fun j ↦ ((t j : ℝ) : ℂ)) = S.vec (S.wg r a t) := by
  show Complex.exp (∑ j, ((t j : ℝ) : ℂ)) • S.contG r a (fun j ↦ ((t j : ℝ) : ℂ)) = _
  rw [S.contG_ofReal hL hA hsym hG hD r a ht, smul_smul]
  have h1 : Complex.exp (∑ j, ((t j : ℝ) : ℂ)) * ((Real.exp (-(∑ j, t j)) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sum, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero]
  rw [h1, one_smul]

/-- The bound of the vector at complex gaps: that of G7 with the factor `e^{Re ζ_j}`. -/
theorem norm_cw_le (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (r : ℕ) (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) :
    ‖S.cw r a ζ‖ ≤ (∏ j, Real.exp (ζ j).re) *
      (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
        ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2))) := by
  have h2 : ‖Complex.exp (∑ j, ζ j)‖ = ∏ j, Real.exp (ζ j).re := by
    rw [Complex.norm_exp, Complex.re_sum, Real.exp_sum]
  show ‖Complex.exp (∑ j, ζ j) • S.contG r a ζ‖ ≤ _
  rw [norm_smul, h2]
  exact mul_le_mul_of_nonneg_left (S.norm_contG_le hL hA hsym hG r a hζ)
    (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le)

/-! ## T2. The identity of the adjoint at complex gaps -/

/-- The identity of the adjoint for two words with the same first letter, at real gaps. -/
lemma inner_wg_cons (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner) {e : ι}
    (he : ∀ P : Gen, S.vec (S.pre e P) = S.vec P) (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι)
    (t t' : Fin (r + 1) → ℝ) :
    inner ℂ (S.vec (S.wg (r + 1) (Fin.cons b a') t))
        (S.vec (S.wg (r + 1) (Fin.cons b a') t')) =
      inner ℂ (S.vec (S.wg (r + 1) (Fin.cons e a') t))
        (S.vec (S.wg (r + 1) (Fin.cons (S.mul (S.adj b) b) a') t')) := by
  rw [S.wg_cons r b a' t, S.wg_cons r b a' t', S.wg_cons r e a' t,
    S.wg_cons r (S.mul (S.adj b) b) a' t', hA b, he, hL.vec_mul]

/-- **T2.** The identity of the adjoint at complex gaps. -/
theorem inner_cw_cons (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) {e : ι}
    (he : ∀ P : Gen, S.vec (S.pre e P) = S.vec P) (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι)
    {ζ ζ' : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1)) (hζ' : ζ' ∈ halfN (r + 1)) :
    inner ℂ (S.cw (r + 1) (Fin.cons b a') ζ) (S.cw (r + 1) (Fin.cons b a') ζ') =
      inner ℂ (S.cw (r + 1) (Fin.cons e a') ζ)
        (S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a') ζ') := by
  have hd : ∀ (x : ι) (u : K), DifferentiableOn ℂ
      (fun ξ : Fin (r + 1) → ℂ ↦ innerCLM u (S.cw (r + 1) (Fin.cons x a') ξ)) (halfN (r + 1)) :=
    fun x u ↦ (innerCLM u).differentiable.comp_differentiableOn
      (S.differentiableOn_cw hL hA hsym hG (r + 1) (Fin.cons x a'))
  -- the first vectors at real gaps, the second at complex gaps
  have step1 : ∀ t ∈ orthant (r + 1), ∀ ξ ∈ halfN (r + 1),
      inner ℂ (S.vec (S.wg (r + 1) (Fin.cons b a') t)) (S.cw (r + 1) (Fin.cons b a') ξ) =
        inner ℂ (S.vec (S.wg (r + 1) (Fin.cons e a') t))
          (S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a') ξ) := by
    intro t ht ξ hξ
    have hEq := eqOn_halfN_of_eqOn_orthant
      (hd b (S.vec (S.wg (r + 1) (Fin.cons b a') t)))
      (hd (S.mul (S.adj b) b) (S.vec (S.wg (r + 1) (Fin.cons e a') t)))
      (fun t' ht' ↦ by
        show innerCLM _ (S.cw (r + 1) (Fin.cons b a') (fun j ↦ ((t' j : ℝ) : ℂ))) =
          innerCLM _ (S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a') (fun j ↦ ((t' j : ℝ) : ℂ)))
        rw [innerCLM_apply, innerCLM_apply, S.cw_ofReal hL hA hsym hG hD (r + 1) _ ht',
          S.cw_ofReal hL hA hsym hG hD (r + 1) _ ht']
        exact S.inner_wg_cons hL hA he r b a' t t') hξ
    simpa only [innerCLM_apply] using hEq
  -- the second vectors fixed, the first continued: the conjugates are in the linear slot
  have hEq2 := eqOn_halfN_of_eqOn_orthant
    (hd b (S.cw (r + 1) (Fin.cons b a') ζ'))
    (hd e (S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a') ζ'))
    (fun t ht ↦ by
      show innerCLM _ (S.cw (r + 1) (Fin.cons b a') (fun j ↦ ((t j : ℝ) : ℂ))) =
        innerCLM _ (S.cw (r + 1) (Fin.cons e a') (fun j ↦ ((t j : ℝ) : ℂ)))
      rw [innerCLM_apply, innerCLM_apply, S.cw_ofReal hL hA hsym hG hD (r + 1) _ ht,
        S.cw_ofReal hL hA hsym hG hD (r + 1) _ ht, ← inner_conj_symm, step1 t ht ζ' hζ',
        inner_conj_symm]) hζ
  have h3 : inner ℂ (S.cw (r + 1) (Fin.cons b a') ζ') (S.cw (r + 1) (Fin.cons b a') ζ) =
      inner ℂ (S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a') ζ')
        (S.cw (r + 1) (Fin.cons e a') ζ) := by
    simpa only [innerCLM_apply] using hEq2
  rw [← inner_conj_symm, h3, inner_conj_symm]

/-! ## T3. The doubling at complex gaps -/

/-- **T3.** The doubling at complex gaps. -/
theorem cw_doubling (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) {e : ι}
    (he : ∀ P : Gen, S.vec (S.pre e P) = S.vec P) (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι)
    {ζ : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1)) :
    ‖S.cw (r + 1) (Fin.cons b a') ζ‖ ^ 2 ≤
      ‖S.cw (r + 1) (Fin.cons e a') ζ‖ *
        ‖S.cw (r + 1) (Fin.cons (S.mul (S.adj b) b) a') ζ‖ := by
  have h := S.inner_cw_cons hL hA hsym hG hD he r b a' hζ hζ
  have h1 : ‖S.cw (r + 1) (Fin.cons b a') ζ‖ ^ 2 =
      RCLike.re (inner ℂ (S.cw (r + 1) (Fin.cons b a') ζ)
        (S.cw (r + 1) (Fin.cons b a') ζ)) :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h1, h]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The doubling at complex gaps, iterated. -/
theorem cw_doubling_iter (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) {e : ι}
    (he : ∀ P : Gen, S.vec (S.pre e P) = S.vec P) (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι)
    {ζ : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1)) (n : ℕ) :
    ‖S.cw (r + 1) (Fin.cons b a') ζ‖ ^ (2 ^ n) ≤
      ‖S.cw (r + 1) (Fin.cons e a') ζ‖ ^ (2 ^ n - 1) *
        ‖S.cw (r + 1) (Fin.cons (S.doubled b n) a') ζ‖ :=
  iter_sq_le (g := fun k ↦ ‖S.cw (r + 1) (Fin.cons (S.doubled b k) a') ζ‖)
    (fun k ↦ norm_nonneg _) (norm_nonneg _)
    (fun k ↦ S.cw_doubling hL hA hsym hG hD he r (S.doubled b k) a' hζ) n

end WordSystem

end

end Aperanton.MellinGap
