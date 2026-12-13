/-
  Aperanton/OffDiagWordTube4D.lean -- ROW U0, ITS FIRST SENTENCE: THE SYSTEM OF WORDS OF THE DATUM
  HAS (O1) TO (O4) WITH THE TRANSLATIONS OF THE SPACE.  The empty list is the unit letter; a letter
  is translated by translating its function; the continuity in the translations is derived.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 51.5, row U0
  (staked 2026-11-17 05:42 EST, before any line of this file).  Nothing here is on a lattice.

  `S` is a family with the laws of a limit (`OffDiagLimitLaws C₀ S`), `D` its datum, `[P]` the
  vector `chainVec hS P` of a generator, `V y = Cx.map (spaceOp hS y)` the translation of the space
  by `y ∈ ℝ³` on the complexified space of the datum.

  What is proved.
   `l1n_transFn`: a translation does not move the `L¹` norm of a one-point function.
   `Letter.strans`: the letter with its function translated by a vector of the space; its times,
       its length and its margin do not move.  `stransM`, `tauM`: the same on the letters of margin
       at least `μ` and on their lists.
   `pre_strans`, `preList_strans`: a letter (a list of letters) before a generator, both
       translated, is the translate of the letter (the list) before the generator.
   `map_spaceOp_chainVec_preList`: `V y [l · P] = [(τ_y l) · (P translated by y)]`.
   `wordSys_transLaws`: the laws of the translations in the system of the datum (`TransLaws`):
       `V y` commutes with the semigroup, fixes the vacuum, and
       `[P'] = V y [P]  ⟹  [(τ_y a) · P'] = V y [a · P]`
       (the last through `WordSystem.vec_pre_congr`: a letter before a generator descends to the
       vectors).
   U0  `wordSys_tubeHyp`: the system of words of the datum has `TubeHyp`, with `ord` the length of
       a list, `ν` the product of `growA C₀ μ · ‖g‖_{L¹}` over its letters, `c = growC μ`, `β = 2`,
       `V` the translations of the space, `τ = tauM` and the unit letter `[]`.

  NOT proved here: the cone (O5) for the datum (row C6 and its last clause), so not yet T9 for the
  datum; rows U1 to U4.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTimeGapLimit4D
import Aperanton.OffDiagBoostPair4D
import Aperanton.MellinTransContinuity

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
open Aperanton.OffDiagBoostCurves (map_spaceOp_chainVec)
open Aperanton.MellinGap (WordSystem IsContrSemi IsSymm orthant halfN contK)

noncomputable section

/-! ## The `L¹` norm of a translate -/

/-- A translation does not move the `L¹` norm of a one-point function. -/
lemma l1n_transFn (a : Spacetime4) (f : SchwartzMap Spacetime4 ℂ) :
    l1n (transFn a f) = l1n f := by
  unfold l1n
  exact integral_sub_right_eq_self (fun v : Spacetime4 ↦ ‖f v‖) a

/-! ## A letter translated by a vector of the space -/

/-- **A LETTER TRANSLATED BY A VECTOR OF THE SPACE**: its function is translated; its times, its
length and its margin do not move; its radius is that of `transFn_bdd`. -/
def Letter.strans (s : Fin 3 → ℝ) (L : Letter) : Letter where
  g := transFn (spaceVec s) L.g
  a := L.a
  b := L.b
  c := L.c
  R := 2 * (L.R + 1 + euclidNormSq4 (spaceVec s))
  ha := L.ha
  hab := L.hab
  hbc := L.hbc
  hR := by
    have h1 := L.hR
    have h2 := euclidNormSq4_nonneg' (spaceVec s)
    linarith
  hreal := fun v ↦ L.hreal (v - spaceVec s)
  hbdd := transFn_bdd L.hR L.hbdd (spaceVec s)
  hslab := fun v hv ↦ by
    have hs := L.hslab (v - spaceVec s) hv
    have e0 : (v - spaceVec s) 0 = v 0 := by
      show v 0 - spaceVec s 0 = v 0
      rw [spaceVec_time, sub_zero]
    rw [e0] at hs
    exact hs

lemma Letter.strans_margin (s : Fin 3 → ℝ) (L : Letter) : (L.strans s).margin = L.margin := rfl

lemma Letter.strans_g (s : Fin 3 → ℝ) (L : Letter) :
    (L.strans s).g = transFn (spaceVec s) L.g := rfl

lemma Letter.strans_c (s : Fin 3 → ℝ) (L : Letter) : (L.strans s).c = L.c := rfl

/-- The translate of a letter of margin at least `μ`. -/
def stransM {μ : ℝ} (s : Fin 3 → ℝ) (L : LetterM μ) : LetterM μ :=
  ⟨L.1.strans s, by rw [Letter.strans_margin]; exact L.2⟩

/-- **THE TRANSLATION OF THE LETTERS OF THE SYSTEM**: every letter of the list is translated. -/
def tauM {μ : ℝ} (s : Fin 3 → ℝ) (l : List (LetterM μ)) : List (LetterM μ) := l.map (stransM s)

lemma lettersOf_tauM {μ : ℝ} (s : Fin 3 → ℝ) : ∀ l : List (LetterM μ),
    lettersOf (tauM s l) = (lettersOf l).map (Letter.strans s)
  | [] => rfl
  | L :: l => by
    show L.1.strans s :: lettersOf (tauM s l) =
      L.1.strans s :: (lettersOf l).map (Letter.strans s)
    rw [lettersOf_tauM s l]

lemma tauM_length {μ : ℝ} (s : Fin 3 → ℝ) (l : List (LetterM μ)) :
    (tauM s l).length = l.length := by
  simp [tauM]

/-- The size of a list of letters does not move under a translation. -/
lemma nuL_map_strans (A : ℝ) (s : Fin 3 → ℝ) : ∀ l : List Letter,
    nuL A (l.map (Letter.strans s)) = nuL A l
  | [] => rfl
  | L :: l => by
    show nuL A (L.strans s :: l.map (Letter.strans s)) = nuL A (L :: l)
    rw [nuL_cons, nuL_cons, nuL_map_strans A s l, Letter.strans_g, l1n_transFn]

lemma nuL_tauM {μ : ℝ} (A : ℝ) (s : Fin 3 → ℝ) (l : List (LetterM μ)) :
    nuL A (lettersOf (tauM s l)) = nuL A (lettersOf l) := by
  rw [lettersOf_tauM, nuL_map_strans]

/-! ## A letter before a generator, both translated -/

/-- The functions of a translated letter before a translated generator. -/
lemma preFn_strans (s : Fin 3 → ℝ) (L : Letter) (Q : PChain) (k : Fin (Q.r + 1)) :
    preFn (L.strans s) (Q.strans s) k = transFn (spaceVec s) (preFn L Q k) := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · exact (preFn_zero (L.strans s) (Q.strans s)).trans
      (congrArg (transFn (spaceVec s)) (preFn_zero L Q).symm)
  · exact (preFn_succ (L.strans s) (Q.strans s) j).trans
      ((transFn_shiftFn_comm (spaceVec s) L.c (Q.f j)).symm.trans
        (congrArg (transFn (spaceVec s)) (preFn_succ L Q j).symm))

/-- **A LETTER BEFORE A GENERATOR, BOTH TRANSLATED, IS THE TRANSLATE OF THE LETTER BEFORE THE
GENERATOR.** -/
theorem pre_strans (s : Fin 3 → ℝ) (L : Letter) (Q : PChain) :
    pre (L.strans s) (Q.strans s) = (pre L Q).strans s :=
  PChain.eq_of_f (funext fun k ↦ preFn_strans s L Q k)

/-- The same for a list of letters. -/
theorem preList_strans (s : Fin 3 → ℝ) : ∀ (l : List Letter) (Q : PChain),
    preList (l.map (Letter.strans s)) (Q.strans s) = (preList l Q).strans s
  | [], Q => rfl
  | L :: l, Q => by
    show pre (L.strans s) (preList (l.map (Letter.strans s)) (Q.strans s)) =
      (pre L (preList l Q)).strans s
    rw [preList_strans s l Q, pre_strans]

/-! ## The translations of the space in the system of the datum -/

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- The translation of the space on the vector of a list of letters before a generator. -/
theorem map_spaceOp_chainVec_preList (hS : OffDiagOSHyp S) {μ : ℝ} (y : Fin 3 → ℝ)
    (a : List (LetterM μ)) (P : PChain) :
    Cx.map (spaceOp hS y) (chainVec hS (preList (lettersOf a) P)) =
      chainVec hS (preList (lettersOf (tauM y a)) (P.strans y)) := by
  rw [map_spaceOp_chainVec, lettersOf_tauM, preList_strans]

/-- **THE LAWS OF THE TRANSLATIONS OF THE SPACE IN THE SYSTEM OF THE DATUM.** -/
theorem wordSys_transLaws (hS : OffDiagOSHyp S) (μ : ℝ) :
    (wordSys hS μ).TransLaws (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) tauM where
  comm := fun {t} ht y v ↦ by
    show Cx.map (osSemigroup (osDataOfOffDiag hS) t) (Cx.map (spaceOp hS y) v) =
      Cx.map (spaceOp hS y) (Cx.map (osSemigroup (osDataOfOffDiag hS) t) v)
    have h := congrArg Cx.map (spaceOp_commute_semigroup hS y ht.le)
    rw [Cx.map_mul, Cx.map_mul] at h
    have h2 : Cx.map (spaceOp hS y) (Cx.map (osSemigroup (osDataOfOffDiag hS) t) v) =
        Cx.map (osSemigroup (osDataOfOffDiag hS) t) (Cx.map (spaceOp hS y) v) :=
      DFunLike.congr_fun h v
    exact h2.symm
  base := fun y ↦ by
    show Cx.map (spaceOp hS y) (chainVec hS vac) = chainVec hS vac
    rw [map_spaceOp_chainVec, vac_strans]
  pre := fun y a P P' h ↦ by
    have h' : chainVec hS P' = Cx.map (spaceOp hS y) (chainVec hS P) := h
    have e2 : chainVec hS P' = chainVec hS (P.strans y) := by
      rw [h', map_spaceOp_chainVec]
    show chainVec hS (preList (lettersOf (tauM y a)) P') =
      Cx.map (spaceOp hS y) (chainVec hS (preList (lettersOf a) P))
    rw [map_spaceOp_chainVec_preList hS y a P]
    exact (wordSys hS μ).vec_pre_congr (wordSys_vec_mul hS μ) (wordSys_adjInner hS μ)
      (tauM y a) e2

/-! ## Row U0, its first sentence -/

/-- **ROW U0: THE SYSTEM OF WORDS OF THE DATUM HAS (O1) TO (O4) WITH THE TRANSLATIONS OF THE
SPACE.**  The unit letter is the empty list; the continuity in the translations (O4) is derived
(`WordSystem.TubeHyp.of_transLaws`). -/
theorem wordSys_tubeHyp {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S) {μ : ℝ}
    (hμ : 0 < μ) :
    (wordSys (hlaws.osHyp hC₀) μ).TubeHyp List.length
      (fun l ↦ nuL (growA C₀ μ) (lettersOf l)) (growC μ) 2
      (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp (hlaws.osHyp hC₀) y)) tauM [] :=
  Aperanton.MellinGap.WordSystem.TubeHyp.of_transLaws (wordSys_laws hC₀ hlaws hμ)
    (wordSys_adjInner (hlaws.osHyp hC₀) μ) (isSymm_os _) (wordSys_growth hC₀ hlaws hμ)
    (dense_span_chainVec (hlaws.osHyp hC₀)) (wordSys_transLaws (hlaws.osHyp hC₀) μ)
    (fun P ↦ rfl) rfl (le_of_eq (nuL_nil _))
    (fun y a ↦ tauM_length y a) (fun y a ↦ le_of_eq (nuL_tauM _ y a))
    (fun v ↦ continuous_cxmap_apply (continuous_spaceOp_apply (hlaws.osHyp hC₀)) v)
    (fun y v ↦ (Cx_norm_map_of_norm (norm_spaceOp (hlaws.osHyp hC₀) y) v).le)

end

end Aperanton.OffDiagTimeGap

#print axioms Aperanton.OffDiagTimeGap.pre_strans
#print axioms Aperanton.OffDiagTimeGap.preList_strans
#print axioms Aperanton.OffDiagTimeGap.wordSys_transLaws
#print axioms Aperanton.OffDiagTimeGap.wordSys_tubeHyp
