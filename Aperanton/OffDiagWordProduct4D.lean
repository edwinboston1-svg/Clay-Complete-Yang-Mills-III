/-
  Aperanton/OffDiagWordProduct4D.lean -- ROW E4 OF THE CLAY SPEC PAGE'S SECTION 56: THE WORD OF ONE
  LETTER, WITH TRANSLATIONS OF THE SPACE IN ITS GAPS, IS THE FAMILY ON A PRODUCT OF TRANSLATES OF
  THE FUNCTION OF THE LETTER.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 56
  (staked alone, `b2a18acd41`, 2026-11-18 10:16 EST, before any line of this file), row E4.

  The objects.
   `evalP P x`: the product of the functions of a generator `P` at the points `x 0, x 1, …` of a
   sequence.  `seqOf x`: a configuration of `n` points as a sequence.
   `wpos c m t y`: the positions of the letters of a word of `m + 1` letters of length `c`, with the
   gaps `t` and the translations `y`: `wpos 0 = 0` and
   `wpos (k + 1) - wpos k = (c + t k) e₀ + (y k)` (`wpos_zero`, `wpos_succ_sub`).

  What is proved.
   The rules of `evalP`: `evalP_vac`, `evalP_pre` (a letter before a generator), `evalP_shift`,
   `evalP_shiftT`, `evalP_strans`.
   `svN_eq_of_cast`: the family at an order written in two ways.
   `pairVal_vac_eq_svN`: for a generator `P` of order `n` and a Schwartz function `G` on the
   configurations of `n` points with `G x = evalP P (seqOf x)`: `pairVal S vac P = svN S n G`.
   `wg_tauM`: the generator of a word all of whose letters are translated by `s` is the translate
   by `s` of the generator of the word (positive gaps).
   `wordOne_zero`, `wordOne_succ`, `wordOne_r`: the generator of the word of one letter `Λ` with
   the translations `y` in its gaps, as a letter before a shifted translate of the shorter word;
   its order is `m + 1`.
   `evalP_wordOne`: its product at a sequence `x` is `∏_{k ≤ m} Λ.g (x k - wpos k)`.
   E4  `pairVal_wordOne`: for positive gaps `t`, translations `y` and a Schwartz function `G` with
       `G x = ∏_k Λ.g (x k - wpos Λ.c m t y k)`:
           `pairVal S vac (wg m (trl tauM m (fun _ ↦ [Λ]) y) t) = svN S (m + 1) G`.

  Against the stake: the positions are written from the first letter (the stake writes them from
  the centre `s₀ e₀` of a bump, which is the function of the letter here); the sentence of the
  stake about `S (m+1) Ψ^n_u = G^{s₀}_n(gap_{s₀}(u))` is the consequence drawn in row E6's file.
  NOT proved here: rows E6, E7.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagWordTube4D
import Aperanton.OffDiagL1Extension4D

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
open Aperanton.MellinGap (WordSystem trl trl_cons)
open Aperanton.OffDiagL1 (svN svN_val)

noncomputable section

/-! ## The product of the functions of a generator at a sequence of points -/

/-- The product of the functions of a generator at the points of a sequence. -/
def evalP (P : PChain) (x : ℕ → Spacetime4) : ℂ := ∏ j : Fin P.r, P.f j (x j)

lemma evalP_vac (x : ℕ → Spacetime4) : evalP vac x = 1 := by
  unfold evalP
  exact Fin.prod_univ_zero _

/-- A letter before a generator: the function of the letter at the first point, and the generator
at the later points moved back by the length of the letter. -/
lemma evalP_pre (L : Letter) (Q : PChain) (x : ℕ → Spacetime4) :
    evalP (pre L Q) x = L.g (x 0) * evalP Q (fun i ↦ x (i + 1) - timeVec L.c) := by
  have h1 : evalP (pre L Q) x = ∏ j : Fin (Q.r + 1), preFn L Q j (x j) := rfl
  rw [h1, Fin.prod_univ_succ]
  have h2 : preFn L Q 0 (x ((0 : Fin (Q.r + 1)) : ℕ)) = L.g (x 0) := by
    show preFn L Q 0 (x 0) = L.g (x 0)
    rw [preFn_zero]
  have h3 : ∀ k : Fin Q.r, preFn L Q k.succ (x ((k.succ : Fin (Q.r + 1)) : ℕ)) =
      Q.f k (x ((k : ℕ) + 1) - timeVec L.c) := by
    intro k
    show preFn L Q k.succ (x ((k : ℕ) + 1)) = Q.f k (x ((k : ℕ) + 1) - timeVec L.c)
    rw [preFn_succ, shiftFn_apply]
  rw [h2]
  refine congrArg (fun z : ℂ ↦ L.g (x 0) * z) ?_
  exact Finset.prod_congr rfl fun k _ ↦ h3 k

lemma evalP_shift (P : PChain) {t : ℝ} (ht : 0 ≤ t) (x : ℕ → Spacetime4) :
    evalP (P.shift t ht) x = evalP P (fun i ↦ x i - timeVec t) := rfl

lemma evalP_shiftT (P : PChain) {t : ℝ} (ht : 0 ≤ t) (x : ℕ → Spacetime4) :
    evalP (shiftT t P) x = evalP P (fun i ↦ x i - timeVec t) := by
  rw [shiftT_of_nonneg ht]
  exact evalP_shift P ht x

lemma evalP_strans (P : PChain) (s : Fin 3 → ℝ) (x : ℕ → Spacetime4) :
    evalP (P.strans s) x = evalP P (fun i ↦ x i - spaceVec s) := rfl

/-! ## The family at the product of a generator -/

/-- A configuration of `n` points as a sequence (`0` after the last point). -/
def seqOf {n : ℕ} (x : SpacetimeN n) (i : ℕ) : Spacetime4 := if h : i < n then x ⟨i, h⟩ else 0

lemma seqOf_val {n : ℕ} (x : SpacetimeN n) (k : Fin n) : seqOf x k = x k := by
  unfold seqOf
  exact dite_eq_left k.2

/-- The family at an order written in two ways. -/
lemma svN_eq_of_cast (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) {n n' : ℕ} (h : n = n')
    (F : OffDiagSchwartzSubmodule n) (G : SchwartzMap (SpacetimeN n') ℂ)
    (hG : ∀ x : SpacetimeN n', G x = F.1 (fun k ↦ x (Fin.cast h k))) :
    svN S n' G = S n F := by
  subst h
  have e : G = F.1 := by
    ext x
    exact hG x
  rw [e]
  exact svN_val n F

/-- **THE FAMILY ON THE REFLECTED PRODUCT OF THE VACUUM WITH A GENERATOR IS THE FAMILY ON THE
PRODUCT OF THE FUNCTIONS OF THE GENERATOR.** -/
theorem pairVal_vac_eq_svN (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (P : PChain) {n : ℕ}
    (h : P.r = n) (G : SchwartzMap (SpacetimeN n) ℂ)
    (hG : ∀ x : SpacetimeN n, G x = evalP P (seqOf x)) :
    pairVal S vac P = svN S n G := by
  have h0 : vac.toChain.r + P.toChain.r = n := by
    show 0 + P.r = n
    rw [zero_add, h]
  refine (svN_eq_of_cast S h0 (timeOrderedOSPairOffDiag vac.toChain P.toChain) G
    fun x ↦ ?_).symm
  refine (hG x).trans (Eq.symm ?_)
  show (timeOrderedOSPairOffDiag vac.toChain P.toChain).1 (fun k ↦ x (Fin.cast h0 k)) =
    ∏ j : Fin P.toChain.r, P.f j (seqOf x j)
  refine (timeOrderedOSPairOffDiag_apply vac.toChain P.toChain _).trans ?_
  refine (Fin.prod_univ_add _).trans ?_
  refine (congrArg₂ (· * ·) (Fin.prod_univ_zero _) rfl).trans ?_
  refine (one_mul _).trans ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have e1 : osPairFactors vac.toChain P.toChain (Fin.natAdd vac.toChain.r j) = P.f j :=
    osPairFactors_right vac.toChain P.toChain j
  have hj : (j : ℕ) < n := lt_of_lt_of_eq j.2 h
  have e3 : Fin.cast h0 (Fin.natAdd vac.toChain.r j) = ⟨(j : ℕ), hj⟩ := by
    apply Fin.ext
    show vac.toChain.r + (j : ℕ) = (j : ℕ)
    exact Nat.zero_add _
  have e2 : x (Fin.cast h0 (Fin.natAdd vac.toChain.r j)) = seqOf x (j : ℕ) := by
    rw [e3]
    unfold seqOf
    rw [dite_eq_left hj]
  exact (DFunLike.congr_fun e1 _).trans (congrArg (fun v ↦ P.f j v) e2)

/-! ## A word all of whose letters are translated -/

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **THE GENERATOR OF A WORD ALL OF WHOSE LETTERS ARE TRANSLATED BY `s` IS THE TRANSLATE BY `s` OF
THE GENERATOR OF THE WORD**, at positive gaps. -/
theorem wg_tauM (hS : OffDiagOSHyp S) {μ : ℝ} (s : Fin 3 → ℝ) :
    ∀ (m : ℕ) (b : Fin (m + 1) → List (LetterM μ)) (t : Fin m → ℝ), (∀ j, 0 < t j) →
      (wordSys hS μ).wg m (fun j ↦ tauM s (b j)) t = ((wordSys hS μ).wg m b t).strans s
  | 0, b, t, _ => by
    show preList (lettersOf (tauM s (b 0))) vac = (preList (lettersOf (b 0)) vac).strans s
    rw [lettersOf_tauM, ← preList_strans, vac_strans]
  | m + 1, b, t, ht => by
    have ih := wg_tauM hS s m (Fin.tail b) (Fin.tail t) (fun j ↦ ht j.succ)
    show preList (lettersOf (tauM s (b 0)))
        (shiftT (t 0) ((wordSys hS μ).wg m (fun j ↦ tauM s (Fin.tail b j)) (Fin.tail t))) =
      (preList (lettersOf (b 0))
        (shiftT (t 0) ((wordSys hS μ).wg m (Fin.tail b) (Fin.tail t)))).strans s
    rw [ih, lettersOf_tauM, ← preList_strans, shiftT_of_nonneg (ht 0).le,
      shiftT_of_nonneg (ht 0).le, PChain.strans_shift]

/-! ## The word of one letter -/

/-- The word of one letter at no gap. -/
lemma wordOne_zero (hS : OffDiagOSHyp S) {μ : ℝ} (Λ : LetterM μ) (t : Fin 0 → ℝ)
    (y : Fin 0 → Fin 3 → ℝ) :
    (wordSys hS μ).wg 0 (trl tauM 0 (fun _ ↦ [Λ]) y) t = pre Λ.1 vac := rfl

/-- The constant tuple of letters as a first letter and a constant tuple. -/
lemma const_eq_cons {μ : ℝ} (Λ : LetterM μ) (m : ℕ) :
    (fun _ : Fin (m + 1 + 1) ↦ ([Λ] : List (LetterM μ))) =
      Fin.cons [Λ] (fun _ : Fin (m + 1) ↦ ([Λ] : List (LetterM μ))) := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [Fin.cons_zero]
  · rw [Fin.cons_succ]

/-- **THE WORD OF ONE LETTER, ONE LETTER LONGER**: the letter before the shifted translate of the
shorter word. -/
theorem wordOne_succ (hS : OffDiagOSHyp S) {μ : ℝ} (Λ : LetterM μ) (m : ℕ) (t : Fin (m + 1) → ℝ)
    (y : Fin (m + 1) → Fin 3 → ℝ) (ht : ∀ j, 0 < t j) :
    (wordSys hS μ).wg (m + 1) (trl tauM (m + 1) (fun _ ↦ [Λ]) y) t =
      pre Λ.1 ((((wordSys hS μ).wg m (trl tauM m (fun _ ↦ [Λ]) (Fin.tail y))
        (Fin.tail t)).strans (y 0)).shift (t 0) (ht 0).le) := by
  have hw := wg_tauM hS (y 0) m (trl tauM m (fun _ ↦ [Λ]) (Fin.tail y)) (Fin.tail t)
    (fun j ↦ ht j.succ)
  rw [const_eq_cons Λ m, trl_cons, WordSystem.wg_cons]
  show pre Λ.1 (shiftT (t 0) ((wordSys hS μ).wg m
      (fun j ↦ tauM (y 0) (trl tauM m (fun _ ↦ [Λ]) (Fin.tail y) j)) (Fin.tail t))) = _
  rw [hw, shiftT_of_nonneg (ht 0).le]

/-- The order of the word of one letter. -/
theorem wordOne_r (hS : OffDiagOSHyp S) {μ : ℝ} (Λ : LetterM μ) :
    ∀ (m : ℕ) (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ), (∀ j, 0 < t j) →
      ((wordSys hS μ).wg m (trl tauM m (fun _ ↦ [Λ]) y) t).r = m + 1
  | 0, t, y, _ => rfl
  | m + 1, t, y, ht => by
    rw [wordOne_succ hS Λ m t y ht]
    show ((wordSys hS μ).wg m (trl tauM m (fun _ ↦ [Λ]) (Fin.tail y)) (Fin.tail t)).r + 1 =
      m + 1 + 1
    rw [wordOne_r hS Λ m (Fin.tail t) (Fin.tail y) (fun j ↦ ht j.succ)]

/-- The positions of the letters of a word of letters of length `c` with the gaps `t` and the
translations `y`: the first is `0`, and each next one is the previous one moved by
`(c + t k) e₀ + y k`. -/
def wpos (c : ℝ) : (m : ℕ) → (Fin m → ℝ) → (Fin m → Fin 3 → ℝ) → ℕ → Spacetime4
  | 0, _, _, _ => 0
  | _ + 1, _, _, 0 => 0
  | m + 1, t, y, i + 1 =>
    timeVec (c + t 0) + spaceVec (y 0) + wpos c m (Fin.tail t) (Fin.tail y) i

lemma wpos_zero (c : ℝ) : ∀ (m : ℕ) (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ), wpos c m t y 0 = 0
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

/-- The step of the positions. -/
lemma wpos_succ_sub (c : ℝ) : ∀ (m : ℕ) (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) (j : Fin m),
    wpos c m t y ((j : ℕ) + 1) - wpos c m t y (j : ℕ) = timeVec (c + t j) + spaceVec (y j)
  | 0, _, _, j => j.elim0
  | m + 1, t, y, j => by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · show timeVec (c + t 0) + spaceVec (y 0) + wpos c m (Fin.tail t) (Fin.tail y) 0 - 0 =
        timeVec (c + t 0) + spaceVec (y 0)
      rw [wpos_zero, add_zero, sub_zero]
    · show (timeVec (c + t 0) + spaceVec (y 0) +
          wpos c m (Fin.tail t) (Fin.tail y) ((i : ℕ) + 1)) -
          (timeVec (c + t 0) + spaceVec (y 0) + wpos c m (Fin.tail t) (Fin.tail y) (i : ℕ)) =
        timeVec (c + t i.succ) + spaceVec (y i.succ)
      rw [add_sub_add_left_eq_sub]
      exact wpos_succ_sub c m (Fin.tail t) (Fin.tail y) i

/-- **THE PRODUCT OF THE WORD OF ONE LETTER**: the function of the letter at every point, moved to
its position. -/
theorem evalP_wordOne (hS : OffDiagOSHyp S) {μ : ℝ} (Λ : LetterM μ) :
    ∀ (m : ℕ) (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ), (∀ j, 0 < t j) →
      ∀ x : ℕ → Spacetime4,
        evalP ((wordSys hS μ).wg m (trl tauM m (fun _ ↦ [Λ]) y) t) x =
          ∏ k ∈ Finset.range (m + 1), Λ.1.g (x k - wpos Λ.1.c m t y k)
  | 0, t, y, _, x => by
    rw [wordOne_zero hS Λ t y, evalP_pre, evalP_vac, mul_one]
    refine Eq.symm ((Finset.prod_range_one
      (fun k ↦ Λ.1.g (x k - wpos Λ.1.c 0 t y k))).trans ?_)
    show Λ.1.g (x 0 - 0) = Λ.1.g (x 0)
    rw [sub_zero]
  | m + 1, t, y, ht, x => by
    have ih := evalP_wordOne hS Λ m (Fin.tail t) (Fin.tail y) (fun j ↦ ht j.succ)
    have hR : ∏ k ∈ Finset.range (m + 1 + 1), Λ.1.g (x k - wpos Λ.1.c (m + 1) t y k) =
        Λ.1.g (x 0) * ∏ k ∈ Finset.range (m + 1),
          Λ.1.g (x (k + 1) - timeVec Λ.1.c - timeVec (t 0) - spaceVec (y 0) -
            wpos Λ.1.c m (Fin.tail t) (Fin.tail y) k) := by
      refine (Finset.prod_range_succ'
        (fun k ↦ Λ.1.g (x k - wpos Λ.1.c (m + 1) t y k)) (m + 1)).trans ?_
      refine (mul_comm _ _).trans ?_
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun k _ ↦ ?_)
      · show Λ.1.g (x 0 - 0) = Λ.1.g (x 0)
        rw [sub_zero]
      · show Λ.1.g (x (k + 1) - (timeVec (Λ.1.c + t 0) + spaceVec (y 0) +
            wpos Λ.1.c m (Fin.tail t) (Fin.tail y) k)) =
          Λ.1.g (x (k + 1) - timeVec Λ.1.c - timeVec (t 0) - spaceVec (y 0) -
            wpos Λ.1.c m (Fin.tail t) (Fin.tail y) k)
        rw [timeVec_add]
        congr 1
        abel
    rw [wordOne_succ hS Λ m t y ht, evalP_pre, evalP_shift, evalP_strans, ih, hR]

/-! ## E4. The family on the product of translates of the function of the letter -/

/-- **ROW E4: THE WORD OF ONE LETTER.**  For positive gaps `t`, translations `y`, and a Schwartz
function `G` with `G x = ∏_k Λ.g (x k - wpos Λ.c m t y k)`: the family on the reflected product of
the vacuum with the word is the family at `G`. -/
theorem pairVal_wordOne (hS : OffDiagOSHyp S) {μ : ℝ} (Λ : LetterM μ) (m : ℕ) (t : Fin m → ℝ)
    (y : Fin m → Fin 3 → ℝ) (ht : ∀ j, 0 < t j) (G : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hG : ∀ x : SpacetimeN (m + 1),
      G x = ∏ k : Fin (m + 1), Λ.1.g (x k - wpos Λ.1.c m t y k)) :
    pairVal S vac ((wordSys hS μ).wg m (trl tauM m (fun _ ↦ [Λ]) y) t) = svN S (m + 1) G := by
  refine pairVal_vac_eq_svN S _ (wordOne_r hS Λ m t y ht) G fun x ↦ ?_
  rw [hG x, evalP_wordOne hS Λ m t y ht (seqOf x)]
  refine Eq.trans ?_ (Fin.prod_univ_eq_prod_range
    (fun k ↦ Λ.1.g (seqOf x k - wpos Λ.1.c m t y k)) (m + 1))
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  show Λ.1.g (x k - wpos Λ.1.c m t y k) = Λ.1.g (seqOf x k - wpos Λ.1.c m t y k)
  rw [seqOf_val]

end

end Aperanton.OffDiagTimeGap

#print axioms Aperanton.OffDiagTimeGap.pairVal_vac_eq_svN
#print axioms Aperanton.OffDiagTimeGap.wg_tauM
#print axioms Aperanton.OffDiagTimeGap.wordOne_succ
#print axioms Aperanton.OffDiagTimeGap.evalP_wordOne
#print axioms Aperanton.OffDiagTimeGap.wpos_succ_sub
#print axioms Aperanton.OffDiagTimeGap.pairVal_wordOne
