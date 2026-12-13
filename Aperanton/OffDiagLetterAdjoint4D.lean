/-
  Aperanton/OffDiagLetterAdjoint4D.lean -- THE ADJOINT OF A LETTER OF THE DATUM
  (rows G10 and G10r of the page's section 50).

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 50.6 (row G10)
  and 50.13 (row G10r; staked alone, `fc796c77bf`, before any line of this file).

   `Letter.sharp`: the letter `L♯`, with `g♯(t, x) = g(c − t, x)` (the reflection of `g`
      translated by `c e₀`), the times `[c − b, c − a]`, the same length `c`, and the radius
      `R + |c|`.
   ROW G10r.  `Letter.sharp_sharp_ne`: `L♯♯ ≠ L` for every letter, since
      `(L♯♯).R = L.R + 2|c|` (`Letter.sharp_sharp_R`) and `c > 0`.  The sub-claim `L♯♯ = L` of
      row G10 is false.  What holds: `Letter.sharp_sharp_g` (`(L♯♯).g = L.g`),
      `Letter.sharp_margin` (`(L♯).margin = L.margin`), and `pre_sharp_sharp`
      (`pre L♯♯ Q = pre L Q`, a chain being its functions).
   ROW G10.  `pairVal_pre_sharp`: for a family with the four properties,
      `pairVal S (pre M♯ P) Q = pairVal S P (pre M Q)`.  The reflected product of `pre M♯ P` with
      `Q` is, slot by slot, the translate by `−c e₀` of the reflected product of `P` with
      `pre M Q`; the two products live at the orders `(P.r + 1) + Q.r` and `P.r + (Q.r + 1)`,
      which are equal and not by definition (`S_cast`, the tree's `S_castOD` with the transported
      function given by its values).
   `kern_pre`: `kern S (pre L X) Q = kern S X (pre L♯ Q)`.
   `preList`, `sharpList`, `kern_preList`: the same for a list of letters, with the reversed list
      of the adjoints.

  NOT proved here: W0 and W1, for any family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTimeGapWall4D
import Aperanton.OffDiagTwoPoint4D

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
open Aperanton.OffDiagOSDatum

noncomputable section

/-! ## The reflection of a translate -/

/-- `θ(v − t e₀) = θ v + t e₀`. -/
lemma timeRefl_sub_time (v : Spacetime4) (t : ℝ) :
    timeReflEquiv4 (v - timeVec t) = timeReflEquiv4 v + timeVec t := by
  have h := timeRefl_add_timeVec v (-t)
  rw [timeVec_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  exact h

/-! ## The adjoint of a letter -/

/-- **THE ADJOINT OF A LETTER**: `g♯(t, x) = g(c − t, x)`, the times `[c − b, c − a]`, the same
length, the radius `R + |c|`. -/
def Letter.sharp (L : Letter) : Letter where
  g := shiftFn L.c (reflFn L.g)
  a := L.c - L.b
  b := L.c - L.a
  c := L.c
  R := L.R + |L.c|
  ha := sub_pos.mpr L.hbc
  hab := by linarith [L.hab]
  hbc := by linarith [L.ha]
  hR := by
    have := L.hR
    positivity
  hreal := fun v ↦ L.hreal (timeReflEquiv4 (v - timeVec L.c))
  hbdd := shiftFn_bdd L.hR (reflFn_bdd L.hbdd) L.c
  hslab := by
    intro v hv
    have hv' : L.g (timeReflEquiv4 (v - timeVec L.c)) ≠ 0 := hv
    have hs := L.hslab _ hv'
    have e0 : (timeReflEquiv4 (v - timeVec L.c)) 0 = L.c - v 0 := by
      simp [timeRefl_apply, timeVec]
    rw [e0] at hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

lemma Letter.sharp_g (L : Letter) : L.sharp.g = shiftFn L.c (reflFn L.g) := rfl

lemma Letter.sharp_c (L : Letter) : L.sharp.c = L.c := rfl

lemma Letter.sharp_g_apply (L : Letter) (v : Spacetime4) :
    L.sharp.g v = L.g (timeReflEquiv4 (v - timeVec L.c)) := rfl

/-- The margin of the adjoint is the margin. -/
theorem Letter.sharp_margin (L : Letter) : L.sharp.margin = L.margin := by
  unfold Letter.margin
  show min (L.c - L.b) (L.c - (L.c - L.a)) = min L.a (L.c - L.b)
  rw [sub_sub_cancel, min_comm]

/-- The function of the adjoint of the adjoint is the function. -/
theorem Letter.sharp_sharp_g (L : Letter) : L.sharp.sharp.g = L.g := by
  ext v
  show L.g (timeReflEquiv4 (timeReflEquiv4 (v - timeVec L.c) - timeVec L.c)) = L.g v
  simp only [timeRefl_sub_time, add_sub_cancel_right, sub_add_cancel, timeRefl_timeRefl]

/-- The radius of the adjoint of the adjoint. -/
theorem Letter.sharp_sharp_R (L : Letter) : L.sharp.sharp.R = L.R + 2 * |L.c| := by
  show L.R + |L.c| + |L.c| = L.R + 2 * |L.c|
  ring

/-- **ROW G10r: `L♯♯ ≠ L`**, for every letter: the radius grows by `2|c|`, and `c > 0`. -/
theorem Letter.sharp_sharp_ne (L : Letter) : L.sharp.sharp ≠ L := by
  intro h
  have hR : L.sharp.sharp.R = L.R := congrArg Letter.R h
  rw [Letter.sharp_sharp_R] at hR
  have hc := abs_pos.mpr L.c_pos.ne'
  linarith

/-- **`pre L♯♯ Q = pre L Q`**: a chain is its functions. -/
theorem pre_sharp_sharp (L : Letter) (Q : PChain) : pre L.sharp.sharp Q = pre L Q := by
  unfold pre
  refine PChain.eq_of_f (funext fun k ↦ ?_)
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [preFn_zero, preFn_zero, Letter.sharp_sharp_g]
  · rw [preFn_succ, preFn_succ]
    rfl

/-! ## The family at two equal orders -/

/-- The family at two orders that are equal has the same value on two functions that correspond
under the identification of the slots.  It is the tree's `S_castOD` (the transport `castOD` of
`OffDiagTwoPoint4D`), with the transported function given by its values. -/
lemma S_cast (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) {m n : ℕ} (h : m = n)
    (F : OffDiagSchwartzSubmodule m) (G : OffDiagSchwartzSubmodule n)
    (hFG : ∀ x : SpacetimeN n, G.1 x = F.1 (fun i ↦ x (Fin.cast h i))) :
    S m F = S n G := by
  have e : G = castOD h F := by
    apply Subtype.ext
    ext x
    rw [hFG x, castOD_apply]
  rw [e, S_castOD]

/-! ## Row G10: the identity of the adjoint -/

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **ROW G10, THE IDENTITY OF THE ADJOINT**: `pairVal S (pre M♯ P) Q = pairVal S P (pre M Q)`.
The reflected product of `pre M♯ P` with `Q` is the translate by `−c e₀` of the reflected product
of `P` with `pre M Q`. -/
theorem pairVal_pre_sharp (hS : OffDiagOSHyp S) (M : Letter) (P Q : PChain) :
    pairVal S (pre M.sharp P) Q = pairVal S P (pre M Q) := by
  have hn : P.r + 1 + Q.r = P.r + (Q.r + 1) := by omega
  have key : ∀ x : SpacetimeN (P.r + (Q.r + 1)),
      (offDiagShiftN (P.r + (Q.r + 1)) (-timeVec M.c)
        (timeOrderedOSPairOffDiag P.toChain (pre M Q).toChain)).1 x =
      (timeOrderedOSPairOffDiag (pre M.sharp P).toChain Q.toChain).1
        (fun i ↦ x (Fin.cast hn i)) := by
    intro x
    refine (timeOrderedOSPairOffDiag_apply P.toChain (pre M Q).toChain
      (fun k ↦ x k - -timeVec M.c)).trans ?_
    refine Eq.trans ?_ (timeOrderedOSPairOffDiag_apply (pre M.sharp P).toChain Q.toChain
      (fun i ↦ x (Fin.cast hn i))).symm
    show ∏ k : Fin (P.r + (Q.r + 1)),
        osPairFactors P.toChain (pre M Q).toChain k (x k - -timeVec M.c) =
      ∏ k : Fin (P.r + 1 + Q.r),
        osPairFactors (pre M.sharp P).toChain Q.toChain k (x (Fin.cast hn k))
    have hre := Fin.prod_congr' (fun k : Fin (P.r + (Q.r + 1)) ↦
      osPairFactors P.toChain (pre M Q).toChain k (x k - -timeVec M.c)) hn
    refine hre.symm.trans ?_
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    -- the slot `k'` of the second product that corresponds to the slot `k` of the first
    have hgen : ∀ k' : Fin (P.r + (Q.r + 1)), k' = Fin.cast hn k →
        osPairFactors P.toChain (pre M Q).toChain k' (x k' - -timeVec M.c) =
          osPairFactors (pre M.sharp P).toChain Q.toChain k (x k') := by
      intro k'
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · -- the slot of the letter
          intro hk'
          have e1 : Fin.cast hn (Fin.castAdd Q.r (Fin.last P.r)) =
              Fin.natAdd P.r (0 : Fin (Q.r + 1)) := Fin.ext (by simp)
          have e := hk'.trans e1
          subst e
          refine (DFunLike.congr_fun (osPairFactors_right P.toChain (pre M Q).toChain
            (0 : Fin (Q.r + 1))) _).trans ?_
          refine Eq.trans ?_ (DFunLike.congr_fun
            (osPairFactors_left (pre M.sharp P).toChain Q.toChain (Fin.last P.r)) _).symm
          show preFn M Q 0 (x (Fin.natAdd P.r 0) - -timeVec M.c) =
            reflFn (preFn M.sharp P (Fin.rev (Fin.last P.r))) (x (Fin.natAdd P.r 0))
          rw [Fin.rev_last, preFn_zero, preFn_zero]
          show M.g (x (Fin.natAdd P.r 0) - -timeVec M.c) =
            M.g (timeReflEquiv4 (timeReflEquiv4 (x (Fin.natAdd P.r 0)) - timeVec M.c))
          rw [timeRefl_sub_time, timeRefl_timeRefl, sub_neg_eq_add]
        · -- a slot of `P`
          intro hk'
          have e2 : Fin.cast hn (Fin.castAdd Q.r (Fin.castSucc i')) =
              Fin.castAdd (Q.r + 1) i' := Fin.ext (by simp)
          have e := hk'.trans e2
          subst e
          refine (DFunLike.congr_fun
            (osPairFactors_left P.toChain (pre M Q).toChain i') _).trans ?_
          refine Eq.trans ?_ (DFunLike.congr_fun
            (osPairFactors_left (pre M.sharp P).toChain Q.toChain (Fin.castSucc i')) _).symm
          show reflFn (P.f (Fin.rev i')) (x (Fin.castAdd (Q.r + 1) i') - -timeVec M.c) =
            reflFn (preFn M.sharp P (Fin.rev (Fin.castSucc i'))) (x (Fin.castAdd (Q.r + 1) i'))
          rw [Fin.rev_castSucc, preFn_succ]
          show P.f (Fin.rev i') (timeReflEquiv4 (x (Fin.castAdd (Q.r + 1) i') - -timeVec M.c)) =
            P.f (Fin.rev i') (timeReflEquiv4 (x (Fin.castAdd (Q.r + 1) i')) - timeVec M.c)
          rw [sub_neg_eq_add, timeRefl_add_timeVec]
      · -- a slot of `Q`
        intro hk'
        have e3 : Fin.cast hn (Fin.natAdd (P.r + 1) j) = Fin.natAdd P.r (Fin.succ j) :=
          Fin.ext (by
            show P.r + 1 + (j : ℕ) = P.r + ((j : ℕ) + 1)
            omega)
        have e := hk'.trans e3
        subst e
        refine (DFunLike.congr_fun (osPairFactors_right P.toChain (pre M Q).toChain
          (Fin.succ j)) _).trans ?_
        refine Eq.trans ?_ (DFunLike.congr_fun
          (osPairFactors_right (pre M.sharp P).toChain Q.toChain j) _).symm
        show preFn M Q (Fin.succ j) (x (Fin.natAdd P.r (Fin.succ j)) - -timeVec M.c) =
          Q.f j (x (Fin.natAdd P.r (Fin.succ j)))
        rw [preFn_succ, shiftFn_apply, sub_neg_eq_add, add_sub_cancel_right]
    exact hgen _ rfl
  have h1 : pairVal S (pre M.sharp P) Q =
      S (P.r + (Q.r + 1)) (offDiagShiftN (P.r + (Q.r + 1)) (-timeVec M.c)
        (timeOrderedOSPairOffDiag P.toChain (pre M Q).toChain)) :=
    S_cast S hn (timeOrderedOSPairOffDiag (pre M.sharp P).toChain Q.toChain) _ key
  have h2 : S (P.r + (Q.r + 1)) (offDiagShiftN (P.r + (Q.r + 1)) (-timeVec M.c)
        (timeOrderedOSPairOffDiag P.toChain (pre M Q).toChain)) = pairVal S P (pre M Q) :=
    hS.shift _ _ _
  exact h1.trans h2

/-- **THE IDENTITY OF THE ADJOINT FOR THE KERNEL**: `kern S (pre L X) Q = kern S X (pre L♯ Q)`. -/
theorem kern_pre (hS : OffDiagOSHyp S) (L : Letter) (X Q : PChain) :
    kern S (pre L X) Q = kern S X (pre L.sharp Q) := by
  have h1 : pairVal S (pre L X) Q = pairVal S X (pre L.sharp Q) := by
    have h := pairVal_pre_sharp hS L.sharp X Q
    rw [pre_sharp_sharp] at h
    exact h
  have h2 : pairVal S Q (pre L X) = pairVal S (pre L.sharp Q) X :=
    (pairVal_pre_sharp hS L Q X).symm
  unfold kern
  rw [h1, h2]

/-! ## Lists of letters -/

/-- A list of letters before a chain: the first letter of the list is the outermost. -/
def preList (l : List Letter) (Q : PChain) : PChain := l.foldr pre Q

lemma preList_nil (Q : PChain) : preList [] Q = Q := rfl

lemma preList_cons (L : Letter) (l : List Letter) (Q : PChain) :
    preList (L :: l) Q = pre L (preList l Q) := rfl

lemma preList_append (l₁ l₂ : List Letter) (Q : PChain) :
    preList (l₁ ++ l₂) Q = preList l₁ (preList l₂ Q) := by
  unfold preList
  exact List.foldr_append

/-- The adjoint of a list of letters: the reversed list of the adjoints. -/
def sharpList (l : List Letter) : List Letter := (l.map Letter.sharp).reverse

lemma sharpList_nil : sharpList [] = [] := rfl

lemma sharpList_cons (L : Letter) (l : List Letter) :
    sharpList (L :: l) = sharpList l ++ [L.sharp] := by
  unfold sharpList
  rw [List.map_cons, List.reverse_cons]

lemma sharpList_length (l : List Letter) : (sharpList l).length = l.length := by
  unfold sharpList
  rw [List.length_reverse, List.length_map]

/-- **THE IDENTITY OF THE ADJOINT FOR A LIST OF LETTERS.** -/
theorem kern_preList (hS : OffDiagOSHyp S) : ∀ (l : List Letter) (P Q : PChain),
    kern S (preList l P) Q = kern S P (preList (sharpList l) Q)
  | [], P, Q => rfl
  | L :: l, P, Q => by
    rw [preList_cons, kern_pre hS, kern_preList hS l P (pre L.sharp Q), sharpList_cons,
      preList_append]
    rfl

end

end Aperanton.OffDiagTimeGap

#print axioms Aperanton.OffDiagTimeGap.Letter.sharp
#print axioms Aperanton.OffDiagTimeGap.Letter.sharp_margin
#print axioms Aperanton.OffDiagTimeGap.Letter.sharp_sharp_g
#print axioms Aperanton.OffDiagTimeGap.Letter.sharp_sharp_R
#print axioms Aperanton.OffDiagTimeGap.Letter.sharp_sharp_ne
#print axioms Aperanton.OffDiagTimeGap.pre_sharp_sharp
#print axioms Aperanton.OffDiagTimeGap.S_cast
#print axioms Aperanton.OffDiagTimeGap.pairVal_pre_sharp
#print axioms Aperanton.OffDiagTimeGap.kern_pre
#print axioms Aperanton.OffDiagTimeGap.kern_preList
