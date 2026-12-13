/-
  Aperanton/OffDiagTimeGapLimit4D.lean -- W1 FOR THE FORM OF THE DATUM OF A FAMILY WITH THE LAWS
  OF A LIMIT (row G12 of the page's section 50, its first half), WITH ROW G11s AND THE CONTINUITY
  OF ROW G11.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 50.6 (rows
  G11 and G12) and 50.13 (row G11s; staked alone, `fc796c77bf`, before any line of this file).

  What is proved.
   G11s  `continuousOn_osSemigroupC`: for every datum `D` and every vector `v` of its
      complexified space, `t ↦ osSemigroupC D t v` is continuous on `t > 0`.  With it
      `isContrSemi_os` and `isSymm_os`: the complexified semigroup of a datum is a contraction
      semigroup in the sense of `MellinKernel`, and symmetric.
   `wordSys hS μ`: THE SYSTEM OF WORDS OF THE DATUM.  The space is the complexified space of the
      datum, the semigroup its semigroup, the generators the chains, `vec` the vector of a chain,
      the shift the shift of the chain; the letters are the finite lists of one-point letters of
      margin at least `μ`, `mul` the concatenation, `adj` the reversed list of the adjoints.
      `wordSys_vec_shift`, `wordSys_vec_mul`, `wordSys_adjInner` (the identity of the adjoint, from
      row G10), `wordSys_growth` (the growth, from row G11: `ord` the length, `ν` the product of
      `4 C₀ (1 + (2μ)⁻¹)⁴ ‖g‖_{L¹}`, `c = (1 + (2μ)⁻¹)²`, `β = 2`), `wordSys_laws` (the laws, their
      continuity from row G11′), `dense_span_chainVec` (the complex span of the vectors of the
      chains is dense).
   G11, the continuity  `continuousOn_chainVec_wordChain`: the vector of the chain of a word is
      continuous in the gaps on the open orthant.
   G12, for `kern`  `timeGapWallKern_of_laws`: a family with `OffDiagLimitLaws C₀ S`, `1 ≤ C₀`,
      has `TimeGapWallKern S`, with `κ = 2 (m + 1) m + 2` and
      `Kc = contK ((1 + (2μ)⁻¹)²) 2 m (m + 1) · (4 C₀ (1 + (2μ)⁻¹)⁴)^{m+1}`.

  NOT proved here: `TimeGapWall S` (the same with `S` itself at the real points; it asks the
  invariance under `O(4)` and the reality of `S` on real test functions, rows G0a and G0b), W0,
  for any family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagWordGrowth4D
import Aperanton.OffDiagLetterAdjoint4D
import Aperanton.MellinWordContinuity
import Aperanton.MellinContinuation

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagTimeGap

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime
open Aperanton.MellinGap (WordSystem IsContrSemi IsSymm orthant halfN contK)

noncomputable section

/-! ## The semigroup of a datum -/

section Semigroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **ROW G11s: THE SEMIGROUP OF A DATUM IS CONTINUOUS ON EACH VECTOR**, for `t > 0`. -/
theorem continuousOn_osSemigroupC (D : OSData E) (v : OSHilbertC D) :
    ContinuousOn (fun t : ℝ ↦ osSemigroupC D t v) (Set.Ioi 0) := by
  have hT := isSymContrSemigroup_os D
  have hA := hT.gen_nonneg
  have hA1 := hT.gen_norm_le
  intro t ht
  have ht0 : 0 < t := ht
  have h1 : ContinuousAt (hpow (osSemigroupC D 1)) ((t : ℝ) : ℂ) :=
    continuousAt_hpow hA hA1 (by rw [Complex.ofReal_re]; exact ht0)
  have h2 : ContinuousAt (fun s : ℝ ↦ hpow (osSemigroupC D 1) ((s : ℝ) : ℂ)) t :=
    ContinuousAt.comp (g := hpow (osSemigroupC D 1)) (f := fun s : ℝ ↦ ((s : ℝ) : ℂ)) h1
      Complex.continuous_ofReal.continuousAt
  have hc : ContinuousAt (fun s : ℝ ↦ hpow (osSemigroupC D 1) ((s : ℝ) : ℂ) v) t :=
    h2.clm_apply continuousAt_const
  refine hc.continuousWithinAt.congr (fun s hs ↦ ?_) ?_
  · exact congrArg (fun A : OSHilbertC D →L[ℂ] OSHilbertC D ↦ A v) (hT.eq_hpow hs)
  · exact congrArg (fun A : OSHilbertC D →L[ℂ] OSHilbertC D ↦ A v) (hT.eq_hpow ht0)

/-- The complexified semigroup of a datum is a contraction semigroup, continuous on each
vector. -/
theorem isContrSemi_os (D : OSData E) : IsContrSemi (osSemigroupC D) where
  add := fun {s t} hs ht ↦ (isSymContrSemigroup_os D).add hs ht
  norm_le := fun {t} ht v ↦ by
    have h := (osSemigroupC D t).le_opNorm v
    have h1 := (isSymContrSemigroup_os D).norm_le ht
    calc ‖osSemigroupC D t v‖ ≤ ‖osSemigroupC D t‖ * ‖v‖ := h
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  cont := continuousOn_osSemigroupC D

/-- The complexified semigroup of a datum is symmetric. -/
theorem isSymm_os (D : OSData E) : IsSymm (osSemigroupC D) := by
  intro t ht u v
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    ((isSymContrSemigroup_os D).sa ht) u v

end Semigroup

/-! ## The letters of the system: lists of letters of margin at least `μ` -/

/-- A letter of margin at least `μ`. -/
abbrev LetterM (μ : ℝ) : Type := {L : Letter // μ ≤ L.margin}

/-- The letters of a list of letters of margin at least `μ`. -/
def lettersOf {μ : ℝ} (l : List (LetterM μ)) : List Letter := l.map Subtype.val

lemma lettersOf_cons {μ : ℝ} (L : LetterM μ) (l : List (LetterM μ)) :
    lettersOf (L :: l) = L.1 :: lettersOf l := rfl

lemma lettersOf_append {μ : ℝ} (a b : List (LetterM μ)) :
    lettersOf (a ++ b) = lettersOf a ++ lettersOf b := by
  simp [lettersOf]

lemma lettersOf_length {μ : ℝ} (l : List (LetterM μ)) : (lettersOf l).length = l.length := by
  simp [lettersOf]

/-- The adjoint of a letter of margin at least `μ`. -/
def sharpM {μ : ℝ} (L : LetterM μ) : LetterM μ :=
  ⟨L.1.sharp, by rw [Letter.sharp_margin]; exact L.2⟩

/-- The adjoint of a list: the reversed list of the adjoints. -/
def adjM {μ : ℝ} (l : List (LetterM μ)) : List (LetterM μ) := (l.map sharpM).reverse

lemma adjM_cons {μ : ℝ} (L : LetterM μ) (l : List (LetterM μ)) :
    adjM (L :: l) = adjM l ++ [sharpM L] := by
  unfold adjM
  rw [List.map_cons, List.reverse_cons]

lemma adjM_length {μ : ℝ} (l : List (LetterM μ)) : (adjM l).length = l.length := by
  simp [adjM]

lemma lettersOf_adjM {μ : ℝ} (l : List (LetterM μ)) :
    lettersOf (adjM l) = sharpList (lettersOf l) := by
  induction l with
  | nil => rfl
  | cons L l ih =>
    rw [adjM_cons, lettersOf_append, ih, lettersOf_cons L l, sharpList_cons]
    rfl

/-! ## The size of a list of letters -/

/-- The size of a list of letters: the product of `A · ‖g‖_{L¹}` over its letters. -/
def nuL (A : ℝ) (l : List Letter) : ℝ := (l.map fun L ↦ A * l1n L.g).prod

lemma nuL_nil (A : ℝ) : nuL A [] = 1 := by
  simp [nuL]

lemma nuL_cons (A : ℝ) (L : Letter) (l : List Letter) :
    nuL A (L :: l) = A * l1n L.g * nuL A l := by
  unfold nuL
  rw [List.map_cons, List.prod_cons]

lemma nuL_append (A : ℝ) (l₁ l₂ : List Letter) : nuL A (l₁ ++ l₂) = nuL A l₁ * nuL A l₂ := by
  unfold nuL
  rw [List.map_append, List.prod_append]

lemma nuL_nonneg {A : ℝ} (hA : 0 ≤ A) : ∀ l : List Letter, 0 ≤ nuL A l
  | [] => by
    rw [nuL_nil]
    exact zero_le_one
  | L :: l => by
    rw [nuL_cons]
    exact mul_nonneg (mul_nonneg hA (l1n_nonneg _)) (nuL_nonneg hA l)

/-- The adjoint of a letter has the `L¹` norm of the letter. -/
lemma l1n_sharp (L : Letter) : l1n L.sharp.g = l1n L.g := by
  rw [Letter.sharp_g, l1n_shiftFn, l1n_reflFn]

lemma nuL_sharpList (A : ℝ) : ∀ l : List Letter, nuL A (sharpList l) = nuL A l
  | [] => rfl
  | L :: l => by
    rw [sharpList_cons, nuL_append, nuL_sharpList A l, nuL_cons A L.sharp [], nuL_cons A L l,
      nuL_nil, l1n_sharp]
    ring

/-! ## A list of letters before a chain: goodness, weight, order -/

theorem muGood_preList {μ : ℝ} : ∀ (l : List (LetterM μ)) (Q : PChain),
    MuGood μ Q → MuGood μ (preList (lettersOf l) Q)
  | [], Q, h => h
  | L :: l, Q, h => muGood_pre L.1 L.2 (muGood_preList l Q h)

theorem chainWt_preList (A : ℝ) : ∀ (l : List Letter) (Q : PChain),
    chainWt A (preList l Q) = nuL A l * chainWt A Q
  | [], Q => by
    rw [preList_nil, nuL_nil, one_mul]
  | L :: l, Q => by
    rw [preList_cons, chainWt_pre, chainWt_preList A l Q, nuL_cons]
    ring

theorem preList_r : ∀ (l : List Letter) (Q : PChain), (preList l Q).r = l.length + Q.r
  | [], Q => by
    rw [preList_nil]
    simp
  | L :: l, Q => by
    rw [preList_cons, pre_r, preList_r l Q, List.length_cons]
    omega

/-! ## The system of words of the datum -/

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **THE SYSTEM OF WORDS OF THE DATUM** of a family with the four properties, with letters of
margin at least `μ`. -/
def wordSys (hS : OffDiagOSHyp S) (μ : ℝ) :
    WordSystem (OSHilbertC (osDataOfOffDiag hS)) PChain (List (LetterM μ)) where
  T := osSemigroupC (osDataOfOffDiag hS)
  vec := chainVec hS
  base := vac
  shift := shiftT
  pre := fun l Q ↦ preList (lettersOf l) Q
  adj := adjM
  mul := fun a b ↦ a ++ b

/-- The vector of a shifted chain is the semigroup on the vector of the chain. -/
theorem wordSys_vec_shift (hS : OffDiagOSHyp S) {t : ℝ} (ht : 0 < t) (P : PChain) :
    chainVec hS (shiftT t P) = osSemigroupC (osDataOfOffDiag hS) t (chainVec hS P) := by
  unfold chainVec osSemigroupC
  rw [Cx.map_ofReal, osSemigroup_embed _ ht.le]
  show Cx.ofReal (osEmbed (osDataOfOffDiag hS) (Finsupp.single (shiftT t P) 1)) =
    Cx.ofReal (osEmbed (osDataOfOffDiag hS) (shiftLin t (Finsupp.single P 1)))
  rw [shiftLin_apply, Finsupp.mapDomain_single]

/-- The law of the product of letters: the concatenation. -/
theorem wordSys_vec_mul (hS : OffDiagOSHyp S) (μ : ℝ) (a b : List (LetterM μ)) (P : PChain) :
    (wordSys hS μ).vec ((wordSys hS μ).pre ((wordSys hS μ).mul a b) P) =
      (wordSys hS μ).vec ((wordSys hS μ).pre a ((wordSys hS μ).pre b P)) := by
  show chainVec hS (preList (lettersOf (a ++ b)) P) =
    chainVec hS (preList (lettersOf a) (preList (lettersOf b) P))
  rw [lettersOf_append, preList_append]

/-- **THE IDENTITY OF THE ADJOINT IN THE SYSTEM OF THE DATUM** (from row G10). -/
theorem wordSys_adjInner (hS : OffDiagOSHyp S) (μ : ℝ) : (wordSys hS μ).AdjInner := by
  intro a P Q
  show inner ℂ (chainVec hS (preList (lettersOf a) P)) (chainVec hS Q) =
    inner ℂ (chainVec hS P) (chainVec hS (preList (lettersOf (adjM a)) Q))
  rw [inner_chainVec, inner_chainVec, lettersOf_adjM, kern_preList hS]

/-- The chain of a word of the system: it is `μ`-good, its weight is the product of the sizes of
its letters, and its order is the sum of their lengths. -/
theorem wordSys_wg (hS : OffDiagOSHyp S) {μ : ℝ} (A : ℝ) :
    ∀ (r : ℕ) (a : Fin (r + 1) → List (LetterM μ)) (t : Fin r → ℝ),
      MuGood μ ((wordSys hS μ).wg r a t) ∧
      chainWt A ((wordSys hS μ).wg r a t) = ∏ j, nuL A (lettersOf (a j)) ∧
      ((wordSys hS μ).wg r a t).r = ∑ j, (a j).length
  | 0, a, t => by
    have e : (wordSys hS μ).wg 0 a t = preList (lettersOf (a 0)) vac := rfl
    rw [e]
    refine ⟨muGood_preList (a 0) vac (muGood_vac μ), ?_, ?_⟩
    · rw [chainWt_preList, chainWt_vac, mul_one]
      exact (Fin.prod_univ_one (fun j : Fin (0 + 1) ↦ nuL A (lettersOf (a j)))).symm
    · rw [preList_r]
      show (lettersOf (a 0)).length + 0 = ∑ j : Fin (0 + 1), (a j).length
      rw [add_zero, lettersOf_length]
      exact (Fin.sum_univ_one (fun j : Fin (0 + 1) ↦ (a j).length)).symm
  | r + 1, a, t => by
    obtain ⟨h1, h2, h3⟩ := wordSys_wg hS A r (Fin.tail a) (Fin.tail t)
    have e : (wordSys hS μ).wg (r + 1) a t =
        preList (lettersOf (a 0))
          (shiftT (t 0) ((wordSys hS μ).wg r (Fin.tail a) (Fin.tail t))) := rfl
    rw [e]
    refine ⟨muGood_preList (a 0) _ (muGood_shiftT (t 0) h1), ?_, ?_⟩
    · have e2 : ∏ j : Fin (r + 1 + 1), nuL A (lettersOf (a j)) =
          nuL A (lettersOf (a 0)) * ∏ j : Fin (r + 1), nuL A (lettersOf (a j.succ)) :=
        Fin.prod_univ_succ _
      rw [chainWt_preList, chainWt_shiftT, h2, e2]
      rfl
    · have e3 : ∑ j : Fin (r + 1 + 1), (a j).length =
          (a 0).length + ∑ j : Fin (r + 1), (a j.succ).length := Fin.sum_univ_succ _
      rw [preList_r, shiftT_r, h3, e3, lettersOf_length]
      rfl

/-- **THE GROWTH IN THE SYSTEM OF THE DATUM** (from row G11): `ord` the length of a list, `ν` the
product of `4 C₀ (1 + (2μ)⁻¹)⁴ ‖g‖_{L¹}` over its letters, `c = (1 + (2μ)⁻¹)²`, `β = 2`. -/
theorem wordSys_growth {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S) {μ : ℝ}
    (hμ : 0 < μ) :
    (wordSys (hlaws.osHyp hC₀) μ).Growth List.length
      (fun l ↦ nuL (growA C₀ μ) (lettersOf l)) (growC μ) 2 where
  one_le := one_le_growC hμ
  ord_mul := fun a b ↦ by
    show (a ++ b).length = a.length + b.length
    simp
  ord_adj := fun a ↦ adjM_length a
  nu_nonneg := fun a ↦ nuL_nonneg (growA_nonneg hC₀ hμ) _
  nu_mul := fun a b ↦ le_of_eq (by
    show nuL (growA C₀ μ) (lettersOf (a ++ b)) =
      nuL (growA C₀ μ) (lettersOf a) * nuL (growA C₀ μ) (lettersOf b)
    rw [lettersOf_append, nuL_append])
  nu_adj := fun a ↦ le_of_eq (by
    show nuL (growA C₀ μ) (lettersOf (adjM a)) = nuL (growA C₀ μ) (lettersOf a)
    rw [lettersOf_adjM, nuL_sharpList])
  bound := fun r a t _ ↦ by
    obtain ⟨h1, h2, h3⟩ := wordSys_wg (hlaws.osHyp hC₀) (growA C₀ μ) r a t
    have h := norm_chainVec_le hC₀ hlaws hμ h1
    rw [h2, h3] at h
    exact h

/-- **THE LAWS OF THE SYSTEM OF THE DATUM**, their continuity included (row G11′). -/
theorem wordSys_laws {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S) {μ : ℝ}
    (hμ : 0 < μ) : (wordSys (hlaws.osHyp hC₀) μ).Laws :=
  WordSystem.Laws.of_bdd (isContrSemi_os _)
    (fun {t} ht P ↦ wordSys_vec_shift (hlaws.osHyp hC₀) ht P)
    (wordSys_vec_mul (hlaws.osHyp hC₀) μ) (wordSys_adjInner (hlaws.osHyp hC₀) μ)
    (wordSys_growth hC₀ hlaws hμ).bdd

/-! ## The density -/

/-- **THE COMPLEX SPAN OF THE VECTORS OF THE CHAINS IS DENSE** in the complexified space of the
datum. -/
theorem dense_span_chainVec (hS : OffDiagOSHyp S) :
    Dense (Submodule.span ℂ (Set.range (chainVec hS)) :
      Set (OSHilbertC (osDataOfOffDiag hS))) := by
  obtain ⟨M, hM⟩ : ∃ M : Submodule ℂ (OSHilbertC (osDataOfOffDiag hS)),
      M = Submodule.span ℂ (Set.range (chainVec hS)) := ⟨_, rfl⟩
  rw [← hM]
  have hgen : ∀ P : PChain, chainVec hS P ∈ M := fun P ↦ by
    rw [hM]
    exact Submodule.subset_span ⟨P, rfl⟩
  have h1 : ∀ u : PChain →₀ ℝ, Cx.ofReal (osEmbed (osDataOfOffDiag hS) u) ∈ M := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero =>
      have e : Cx.ofReal (osEmbed (osDataOfOffDiag hS) (0 : PChain →₀ ℝ)) =
          (0 : OSHilbertC (osDataOfOffDiag hS)) := by
        rw [map_zero]
        rfl
      rw [e]
      exact M.zero_mem
    | add u v hu hv =>
      rw [map_add, Cx.ofReal_add]
      exact M.add_mem hu hv
    | single P a =>
      have e : Finsupp.single P a = a • Finsupp.single P (1 : ℝ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e, map_smul, Cx.ofReal_smul]
      exact M.smul_mem _ (hgen P)
  have hcont : Continuous
      (Cx.ofReal : OSHilbert (osDataOfOffDiag hS) → OSHilbertC (osDataOfOffDiag hS)) :=
    continuous_cxMk.comp (continuous_id.prodMk continuous_const)
  have h2 : ∀ x : OSHilbert (osDataOfOffDiag hS), Cx.ofReal x ∈ M.topologicalClosure := by
    intro x
    have hx : x ∈ closure (Set.range (osEmbed (osDataOfOffDiag hS))) :=
      denseRange_osEmbed (osDataOfOffDiag hS) x
    exact map_mem_closure hcont hx (t := (M : Set (OSHilbertC (osDataOfOffDiag hS))))
      (fun y hy ↦ by
        obtain ⟨u, rfl⟩ := hy
        exact h1 u)
  intro z
  have e : z = Cx.ofReal z.re + Complex.I • Cx.ofReal z.im := by
    ext <;> simp
  have hz : z ∈ M.topologicalClosure := by
    rw [e]
    exact M.topologicalClosure.add_mem (h2 _) (M.topologicalClosure.smul_mem _ (h2 _))
  exact hz

/-! ## The words of one-point letters -/

/-- The word of the system whose letters are the one-letter lists is the chain of the word. -/
theorem wordSys_wg_singleton (hS : OffDiagOSHyp S) {μ : ℝ} :
    ∀ (m : ℕ) (L : Fin (m + 1) → Letter) (hL : ∀ j, μ ≤ (L j).margin) (t : Fin m → ℝ),
      (wordSys hS μ).wg m (fun j ↦ ([⟨L j, hL j⟩] : List (LetterM μ))) t = wordChain m L t
  | 0, L, hL, t => rfl
  | m + 1, L, hL, t =>
    congrArg (fun X : PChain ↦ pre (L 0) (shiftT (t 0) X))
      (wordSys_wg_singleton hS m (Fin.tail L) (fun j ↦ hL j.succ) (Fin.tail t))

/-- **ROW G11, THE CONTINUITY**: the vector of the chain of a word of letters of margin at least
`μ` is continuous in the gaps on the open orthant. -/
theorem continuousOn_chainVec_wordChain {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    {μ : ℝ} (hμ : 0 < μ) (m : ℕ) (L : Fin (m + 1) → Letter) (hL : ∀ j, μ ≤ (L j).margin) :
    ContinuousOn (fun t : Fin m → ℝ ↦ chainVec (hlaws.osHyp hC₀) (wordChain m L t))
      (orthant m) := by
  have h := (wordSys_laws hC₀ hlaws hμ).cont m (fun j ↦ ([⟨L j, hL j⟩] : List (LetterM μ)))
  have e : (fun t : Fin m → ℝ ↦ (wordSys (hlaws.osHyp hC₀) μ).vec
        ((wordSys (hlaws.osHyp hC₀) μ).wg m (fun j ↦ ([⟨L j, hL j⟩] : List (LetterM μ))) t)) =
      fun t : Fin m → ℝ ↦ chainVec (hlaws.osHyp hC₀) (wordChain m L t) := by
    funext t
    rw [wordSys_wg_singleton (hlaws.osHyp hC₀) m L hL t]
    rfl
  rw [e] at h
  exact h

/-! ## Row G12, for the form of the datum -/

/-- **ROW G12, W1 FOR THE FORM OF THE DATUM**: a family with the laws of a limit has
`TimeGapWallKern`, with `κ = 2 (m + 1) m + 2`. -/
theorem timeGapWallKern_of_laws {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S) :
    TimeGapWallKern S := by
  intro m μ hμ
  refine ⟨contK (growC μ) 2 m (m + 1) * growA C₀ μ ^ (m + 1), 2 * (m + 1) * m + 2,
    fun L hL ↦ ?_⟩
  obtain ⟨G, hG1, hG2, hG3⟩ := (wordSys (hlaws.osHyp hC₀) μ).timeGap
    (wordSys_laws hC₀ hlaws hμ) (wordSys_adjInner (hlaws.osHyp hC₀) μ) (isSymm_os _)
    (wordSys_growth hC₀ hlaws hμ) (dense_span_chainVec (hlaws.osHyp hC₀))
    (chainVec (hlaws.osHyp hC₀) vac) m (fun j ↦ ([⟨L j, hL j⟩] : List (LetterM μ)))
  refine ⟨G, hG1, ?_, ?_⟩
  · intro t ht
    have e := hG2 t ht
    rw [wordSys_wg_singleton (hlaws.osHyp hC₀) m L hL t] at e
    exact e.trans (inner_chainVec (hlaws.osHyp hC₀) vac (wordChain m L t))
  · intro ζ hζ
    have hv : ‖chainVec (hlaws.osHyp hC₀) vac‖ = 1 :=
      norm_osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀))
    have hsum : ∑ j : Fin (m + 1), List.length ([⟨L j, hL j⟩] : List (LetterM μ)) = m + 1 := by
      simp
    have hnu : ∀ j : Fin (m + 1),
        nuL (growA C₀ μ) (lettersOf ([⟨L j, hL j⟩] : List (LetterM μ))) =
          growA C₀ μ * ∫ v : Spacetime4, ‖(L j).g v‖ := fun j ↦ by
      show nuL (growA C₀ μ) [L j] = growA C₀ μ * l1n (L j).g
      rw [nuL_cons, nuL_nil, mul_one]
    have hprod : ∏ j : Fin (m + 1),
        nuL (growA C₀ μ) (lettersOf ([⟨L j, hL j⟩] : List (LetterM μ))) =
          growA C₀ μ ^ (m + 1) * ∏ j : Fin (m + 1), ∫ v : Spacetime4, ‖(L j).g v‖ := by
      rw [Finset.prod_congr rfl fun j _ ↦ hnu j, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hfac : ∀ j : Fin m,
        Real.exp (ζ j).re * (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (2 * (m + 1) * m + 2)) =
          Real.exp (ζ j).re * ‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (2 * (m + 1) * m + 2) :=
      fun j ↦ (mul_assoc _ _ _).symm
    have h := hG3 ζ hζ
    rw [hsum, hprod, hv, Finset.prod_congr rfl fun j _ ↦ hfac j] at h
    calc ‖G ζ‖ ≤ 1 * (contK (growC μ) 2 m (m + 1) *
          (growA C₀ μ ^ (m + 1) * ∏ j : Fin (m + 1), ∫ v : Spacetime4, ‖(L j).g v‖)) *
          ∏ j : Fin m, (Real.exp (ζ j).re * ‖ζ j‖⁻¹ *
            (‖ζ j‖ / (ζ j).re) ^ (2 * (m + 1) * m + 2)) := h
      _ = contK (growC μ) 2 m (m + 1) * growA C₀ μ ^ (m + 1) *
          (∏ j : Fin (m + 1), ∫ v : Spacetime4, ‖(L j).g v‖) *
          ∏ j : Fin m, (Real.exp (ζ j).re * ‖ζ j‖⁻¹ *
            (‖ζ j‖ / (ζ j).re) ^ (2 * (m + 1) * m + 2)) := by ring

end

end Aperanton.OffDiagTimeGap

#print axioms Aperanton.OffDiagTimeGap.continuousOn_osSemigroupC
#print axioms Aperanton.OffDiagTimeGap.isContrSemi_os
#print axioms Aperanton.OffDiagTimeGap.isSymm_os
#print axioms Aperanton.OffDiagTimeGap.lettersOf_adjM
#print axioms Aperanton.OffDiagTimeGap.nuL_sharpList
#print axioms Aperanton.OffDiagTimeGap.wordSys_vec_shift
#print axioms Aperanton.OffDiagTimeGap.wordSys_vec_mul
#print axioms Aperanton.OffDiagTimeGap.wordSys_adjInner
#print axioms Aperanton.OffDiagTimeGap.wordSys_wg
#print axioms Aperanton.OffDiagTimeGap.wordSys_growth
#print axioms Aperanton.OffDiagTimeGap.wordSys_laws
#print axioms Aperanton.OffDiagTimeGap.dense_span_chainVec
#print axioms Aperanton.OffDiagTimeGap.wordSys_wg_singleton
#print axioms Aperanton.OffDiagTimeGap.continuousOn_chainVec_wordChain
#print axioms Aperanton.OffDiagTimeGap.timeGapWallKern_of_laws
