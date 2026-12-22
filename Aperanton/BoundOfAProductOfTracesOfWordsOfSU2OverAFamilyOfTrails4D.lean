/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LevelOfSU2NearALineOnTheWholeIntervalAndAFactorForEveryLinkOfAChain4D

/-!
# The bound of a product of traces of words of SU(2) over a family of trails

## What it binds
`Letter`, `letterVal`, `wordVal`, `slotLinks`, `GoodOff`, `QFill`, `slotRho`, `WordBound`,
`wordVal_q`, `wordVal_append`, `slotLinks_append`, `matCont_conjTranspose`, `wilsonP_cont` of
root 1998; `su2_wordBound_chain` of root 2007; `QShape` of `Aperanton.Su2SharpEquipartition4D`
and `qn`, `qShape_conjTranspose`, `qn_conjTranspose` of `Aperanton.Su2OneLinkSharpRow4D`;
`MatCont`, `matCont_trace` of root 1979; `spatW`, `sliceHaar3D` (the law of the slice) and
`wilsonP` of `Aperanton.LayerBlockSplit4D` at `charPlaq SU2Group su2FundRep` (Wilson's weight
of SU(2), the weight of the hypothesis `h` of `su2_first_rung_from_tenth_of_centred`,
root 1976).

## The statement it supplies
Root 1998 bounds the integral, against the weight of the slice, of the trace of one word. The
character of a family of closed walks is a product of traces, one for each walk. For a matrix
`B` of quaternion shape `tr A · tr B = tr (A B) + tr (A Bᴴ)`, so the product of the traces of
`n` words is a sum of `2 ^ (n - 1)` traces of single words with the same slots, and the bound
of the words over a set `T` of links holds for the product with the factor `2 ^ (n - 1)`.

## What it proves
* `trace_mul_trace_of_qShape`: the product of two traces, the second of a matrix of
  quaternion shape.
* `daggerLetter`, `daggerWord`, `letterVal_daggerLetter`, `wordVal_singleton`,
  `wordVal_daggerWord`, `slotLinks_reverse`, `slotLinks_map_dagger`, `slotLinks_daggerWord`,
  `fill_mem_daggerWord`, `qFill_dagger`: the conjugate transpose of a word is the word of the
  conjugate transposed letters in the opposite order, with the same links in its slots.
* `goodOff_of_perm`, `perm_slotLinks_dagger_middle`, `fill_mem_dagger_middle`,
  `goodOff_dagger_middle`: a good word stays good when a part of it is conjugate transposed.
* `continuous_trace_wordVal`, `norm_integral_add_le`, `wordBound_family`: for a good family
  of words whose slots hold the links of `T`, the integral of the product of the traces times
  `Φ` against the weight is at most `2 ^ (n - 1) K` times the integral of `‖Φ‖`, `K` a bound
  of the words over `T`.
* `keepLetter`, `walkWord`, `keepLetter_mem`, `keepLetter_not_mem`, `letterVal_keepLetter`,
  `wordVal_walkWord`, `slotLinks_walkWord`, `fill_mem_walkWord`, `goodOff_walkWord`,
  `walkWord_append_flatten`: the word of a walk with the links of `T` in slots and its other
  links as matrix functions.
* `norm_integral_family_le`: the same bound for a family of walks, each a list of links with
  directions, when the links of `T` occur once in the family; a link off `T` may occur more
  than once and `Φ` may see it.
* `su2_norm_integral_family_chain_le`: for `T` a subset of a chain and `β` in the window of
  root 1976, the bound `2 ^ n (27/40) ^ card T` for a family of `n` walks.

## From which hypotheses
The matrix functions of the words are continuous, of quaternion shape, of size at most one,
and do not see the links in the slots; the function `Φ` is continuous and does not see the
links of `T`; for the last statement the sides of the slice are even and at least three and
`32956/100000 ≤ β ≤ 32957/100000`.

## The domain of the theorems
SU(2) with the defining representation at Wilson's weight; every slice.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.FamilyOfTrailsOfSU2OnTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.WordOfMutuallyFreeLinks4D (MatCont matCont_trace)
open Aperanton.Su2OneLinkSharpRow4D (qn qn_conjTranspose qShape_conjTranspose)
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D
open Aperanton.LevelOfSU2NearALine4D (su2_wordBound_chain)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The product of two traces -/

section Traces

/-- **The product of two traces.** For `B` of quaternion shape, `tr A · tr B` is
`tr (A B) + tr (A Bᴴ)`: the sum of `B` and its conjugate transpose is its trace times the
unit matrix. -/
theorem trace_mul_trace_of_qShape (A : Matrix (Fin 2) (Fin 2) ℂ)
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B) :
    A.trace * B.trace = (A * B).trace + (A * Bᴴ).trace := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Complex.star_def]
  rw [hB.1, hB.2]
  simp only [map_neg, Complex.conj_conj]
  ring

end Traces

/-! ## Section 2. The conjugate transpose of a word -/

section Dagger

variable {M : Fin 3 → ℕ}

/-- The conjugate transpose of a letter. -/
def daggerLetter : Letter M → Letter M
  | Letter.slot e b => Letter.slot e (!b)
  | Letter.fill F => Letter.fill fun V ↦ (F V)ᴴ

/-- The conjugate transpose of a word: the letters in the opposite order, each conjugate
transposed. -/
def daggerWord (l : List (Letter M)) : List (Letter M) :=
  (l.map daggerLetter).reverse

theorem letterVal_daggerLetter (x : Letter M) (V : Link3D M → SU2Group) :
    letterVal (daggerLetter x) V = (letterVal x V)ᴴ := by
  cases x with
  | slot e b =>
      cases b
      · rfl
      · change su2FundRep.ρ (V e) = ((su2FundRep.ρ (V e))ᴴ)ᴴ
        rw [Matrix.conjTranspose_conjTranspose]
  | fill F => rfl

theorem wordVal_singleton (x : Letter M) (V : Link3D M → SU2Group) :
    wordVal [x] V = letterVal x V := by
  change letterVal x V * 1 = letterVal x V
  rw [Matrix.mul_one]

/-- The value of the conjugate transpose of a word is the conjugate transpose of its value. -/
theorem wordVal_daggerWord (l : List (Letter M)) (V : Link3D M → SU2Group) :
    wordVal (daggerWord l) V = (wordVal l V)ᴴ := by
  induction l with
  | nil =>
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
      rw [Matrix.conjTranspose_one]
  | cons x l ih =>
      have h : daggerWord (x :: l) = daggerWord l ++ [daggerLetter x] := by
        unfold daggerWord
        rw [List.map_cons, List.reverse_cons]
      rw [h, wordVal_append, wordVal_singleton, ih, letterVal_daggerLetter, wordVal_cons,
        Matrix.conjTranspose_mul]

theorem slotLinks_reverse (l : List (Letter M)) :
    slotLinks l.reverse = (slotLinks l).reverse := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      cases x with
      | slot e b =>
          rw [List.reverse_cons, slotLinks_append, ih, slotLinks_slot e b l, List.reverse_cons]
          rfl
      | fill F =>
          rw [List.reverse_cons, slotLinks_append, ih, slotLinks_fill F l]
          exact List.append_nil _

theorem slotLinks_map_dagger (l : List (Letter M)) :
    slotLinks (l.map daggerLetter) = slotLinks l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      cases x with
      | slot e b =>
          change e :: slotLinks (l.map daggerLetter) = e :: slotLinks l
          rw [ih]
      | fill F =>
          change slotLinks (l.map daggerLetter) = slotLinks l
          exact ih

/-- The conjugate transpose of a word has the links of the word in its slots, in the opposite
order. -/
theorem slotLinks_daggerWord (l : List (Letter M)) :
    slotLinks (daggerWord l) = (slotLinks l).reverse := by
  unfold daggerWord
  rw [slotLinks_reverse, slotLinks_map_dagger]

theorem fill_mem_daggerWord {l : List (Letter M)}
    {F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ}
    (h : Letter.fill F ∈ daggerWord l) :
    ∃ F', Letter.fill F' ∈ l ∧ F = fun V ↦ (F' V)ᴴ := by
  unfold daggerWord at h
  obtain ⟨x, hx, hxF⟩ := List.mem_map.mp (List.mem_reverse.mp h)
  cases x with
  | slot e b =>
      change Letter.slot e (!b) = Letter.fill F at hxF
      exact nomatch hxF
  | fill F' =>
      change Letter.fill (fun V ↦ (F' V)ᴴ) = Letter.fill F at hxF
      exact ⟨F', hx, (Letter.fill.inj hxF).symm⟩

theorem qFill_dagger {F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ} (hF : QFill F) :
    QFill fun V ↦ (F V)ᴴ := by
  refine ⟨matCont_conjTranspose hF.1, fun V ↦ ⟨qShape_conjTranspose (hF.2 V).1, ?_⟩⟩
  change qn (F V)ᴴ ≤ 1
  rw [qn_conjTranspose (hF.2 V).1]
  exact (hF.2 V).2

/-- A word whose slots hold the links of a good word in another order, and whose matrix
functions are matrix functions of that word or their conjugate transposes, is good. -/
theorem goodOff_of_perm {w w' : List (Letter M)} (hw : GoodOff ∅ w)
    (hp : (slotLinks w').Perm (slotLinks w))
    (hf : ∀ F, Letter.fill F ∈ w' →
      Letter.fill F ∈ w ∨ ∃ F', Letter.fill F' ∈ w ∧ F = fun V ↦ (F' V)ᴴ) :
    GoodOff ∅ w' := by
  refine ⟨hp.nodup_iff.mpr hw.1, fun F hF ↦ ?_⟩
  rcases hf F hF with h | ⟨F', hF', rfl⟩
  · exact ⟨(hw.2 F h).1, fun e he hne V x ↦ (hw.2 F h).2 e (hp.mem_iff.mp he) hne V x⟩
  · refine ⟨qFill_dagger (hw.2 F' hF').1, fun e he hne V x ↦ ?_⟩
    change (F' (Function.update V e x))ᴴ = (F' V)ᴴ
    rw [(hw.2 F' hF').2 e (hp.mem_iff.mp he) hne V x]

theorem perm_slotLinks_dagger_middle (l m r : List (Letter M)) :
    (slotLinks ((l ++ daggerWord m) ++ r)).Perm (slotLinks (l ++ (m ++ r))) := by
  simp only [slotLinks_append, slotLinks_daggerWord, List.append_assoc]
  exact ((List.reverse_perm (slotLinks m)).append_right (slotLinks r)).append_left (slotLinks l)

theorem fill_mem_dagger_middle {l m r : List (Letter M)}
    {F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ}
    (h : Letter.fill F ∈ (l ++ daggerWord m) ++ r) :
    Letter.fill F ∈ l ++ (m ++ r) ∨
      ∃ F', Letter.fill F' ∈ l ++ (m ++ r) ∧ F = fun V ↦ (F' V)ᴴ := by
  rcases List.mem_append.mp h with h1 | h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · exact Or.inl (List.mem_append.mpr (Or.inl h2))
    · obtain ⟨F', hF', hFF'⟩ := fill_mem_daggerWord h2
      exact Or.inr ⟨F', List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hF'))), hFF'⟩
  · exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr h1))))

/-- **A part of a good word conjugate transposed.** -/
theorem goodOff_dagger_middle {l m r : List (Letter M)} (h : GoodOff ∅ (l ++ (m ++ r))) :
    GoodOff ∅ ((l ++ daggerWord m) ++ r) :=
  goodOff_of_perm h (perm_slotLinks_dagger_middle l m r) fun _ hF ↦ fill_mem_dagger_middle hF

/-- The trace of a word of letters of quaternion shape is a continuous function of the
field. -/
theorem continuous_trace_wordVal {l : List (Letter M)}
    (hl : ∀ F, Letter.fill F ∈ l → QFill F) :
    Continuous fun V : Link3D M → SU2Group ↦ (wordVal l V).trace :=
  matCont_trace (wordVal_q hl).1

end Dagger

/-! ## Section 3. The product of the traces of a family of words -/

section Family

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The integral against the weight of the slice of a sum of two terms with one bound. -/
theorem norm_integral_add_le (β : ℝ) {X Y Z Φ : (Link3D M → SU2Group) → ℂ} {C : ℝ}
    (hY : Continuous Y) (hZ : Continuous Z) (hΦc : Continuous Φ)
    (hX : ∀ V, X V = Y V + Z V)
    (bY : ‖∫ V, Y V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
      ∂(sliceHaar3D SU2Group M)‖ ≤ C)
    (bZ : ‖∫ V, Z V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
      ∂(sliceHaar3D SU2Group M)‖ ≤ C) :
    ‖∫ V, X V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
      ∂(sliceHaar3D SU2Group M)‖ ≤ 2 * C := by
  have hW : Continuous fun V : Link3D M → SU2Group ↦
      ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_spatW SU2Group (wilsonP_cont β))
  have hI : ∀ {F : (Link3D M → SU2Group) → ℂ}, Continuous F →
      Integrable (fun V ↦ F V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ))
        (sliceHaar3D SU2Group M) := fun hF ↦
    ((hF.mul hΦc).mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : ∫ V, X V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
      ∂(sliceHaar3D SU2Group M) =
      (∫ V, Y V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
        ∂(sliceHaar3D SU2Group M)) +
      ∫ V, Z V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
        ∂(sliceHaar3D SU2Group M) := by
    rw [← integral_add (hI hY) (hI hZ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change X V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) =
      Y V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) +
        Z V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
    rw [hX V]
    ring
  rw [e]
  calc ‖(∫ V, Y V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
          ∂(sliceHaar3D SU2Group M)) +
        ∫ V, Z V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
          ∂(sliceHaar3D SU2Group M)‖
      ≤ ‖∫ V, Y V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
          ∂(sliceHaar3D SU2Group M)‖ +
        ‖∫ V, Z V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
          ∂(sliceHaar3D SU2Group M)‖ := norm_add_le _ _
    _ ≤ C + C := add_le_add bY bZ
    _ = 2 * C := by ring

/-- **The product of the traces of a family of words.** Let `K` bound the words over `T`. For
a word `l` and a list `L` of words that are good together, with the links of `T` in their
slots, and a continuous `Φ` that does not see the links of `T`: the integral of the trace of
`l` times the product of the traces of the words of `L` times `Φ`, against the weight of the
slice, is at most `2 ^ length L` times `K` times the integral of `‖Φ‖`. -/
theorem wordBound_family {β K : ℝ} {T : Finset (Link3D M)} (h : WordBound β T K) :
    ∀ (L : List (List (Letter M))) (l : List (Letter M)), GoodOff ∅ (l ++ L.flatten) →
      (∀ e, e ∈ slotLinks (l ++ L.flatten) ↔ e ∈ T) →
      ∀ Φ : (Link3D M → SU2Group) → ℂ, Continuous Φ →
        (∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
          Φ (Function.update V e x) = Φ V) →
        ‖∫ V, (wordVal l V).trace * (L.map fun m ↦ (wordVal m V).trace).prod * Φ V *
            ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
          2 ^ L.length * K *
            ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  intro L
  induction L with
  | nil =>
      intro l hl hT Φ hΦc hΦ
      simp only [List.flatten_nil, List.append_nil] at hl hT
      have h1 := h l hl hT Φ hΦc hΦ
      simp only [List.map_nil, List.prod_nil, mul_one, List.length_nil, pow_zero, one_mul]
      exact h1
  | cons m L ih =>
      intro l hl hT Φ hΦc hΦ
      rw [List.flatten_cons] at hl hT
      have hfm : ∀ F, Letter.fill F ∈ m → QFill F := fun F hF ↦
        (hl.2 F (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hF))))).1
      have hfL : ∀ m' ∈ L, ∀ F, Letter.fill F ∈ m' → QFill F := fun m' hm' F hF ↦
        (hl.2 F (List.mem_append.mpr (Or.inr (List.mem_append.mpr
          (Or.inr (List.mem_flatten.mpr ⟨m', hm', hF⟩)))))).1
      have hg1 : GoodOff ∅ ((l ++ m) ++ L.flatten) := by
        rw [List.append_assoc]
        exact hl
      have hT1 : ∀ e, e ∈ slotLinks ((l ++ m) ++ L.flatten) ↔ e ∈ T := fun e ↦ by
        rw [List.append_assoc]
        exact hT e
      have hg2 : GoodOff ∅ ((l ++ daggerWord m) ++ L.flatten) := goodOff_dagger_middle hl
      have hT2 : ∀ e, e ∈ slotLinks ((l ++ daggerWord m) ++ L.flatten) ↔ e ∈ T := fun e ↦
        ((perm_slotLinks_dagger_middle l m L.flatten).mem_iff).trans (hT e)
      have b1 := ih (l ++ m) hg1 hT1 Φ hΦc hΦ
      have b2 := ih (l ++ daggerWord m) hg2 hT2 Φ hΦc hΦ
      have hP : Continuous fun V : Link3D M → SU2Group ↦
          (L.map fun m' ↦ (wordVal m' V).trace).prod :=
        continuous_list_prod L fun m' hm' ↦ continuous_trace_wordVal (hfL m' hm')
      have hc1 : Continuous fun V : Link3D M → SU2Group ↦
          (wordVal (l ++ m) V).trace * (L.map fun m' ↦ (wordVal m' V).trace).prod :=
        (continuous_trace_wordVal fun F hF ↦
          (hg1.2 F (List.mem_append.mpr (Or.inl hF))).1).mul hP
      have hc2 : Continuous fun V : Link3D M → SU2Group ↦
          (wordVal (l ++ daggerWord m) V).trace *
            (L.map fun m' ↦ (wordVal m' V).trace).prod :=
        (continuous_trace_wordVal fun F hF ↦
          (hg2.2 F (List.mem_append.mpr (Or.inl hF))).1).mul hP
      have hsplit : ∀ V : Link3D M → SU2Group,
          (wordVal l V).trace * ((m :: L).map fun m' ↦ (wordVal m' V).trace).prod =
            (wordVal (l ++ m) V).trace * (L.map fun m' ↦ (wordVal m' V).trace).prod +
              (wordVal (l ++ daggerWord m) V).trace *
                (L.map fun m' ↦ (wordVal m' V).trace).prod := fun V ↦ by
        rw [List.map_cons, List.prod_cons, ← mul_assoc,
          trace_mul_trace_of_qShape (wordVal l V) ((wordVal_q hfm).2 V).1, add_mul,
          ← wordVal_append, ← wordVal_daggerWord, ← wordVal_append]
      refine le_trans (norm_integral_add_le β hc1 hc2 hΦc hsplit b1 b2) (le_of_eq ?_)
      rw [List.length_cons, pow_succ]
      ring

end Family

/-! ## Section 4. The word of a walk -/

section WalkWords

variable {M : Fin 3 → ℕ}

open Classical in
/-- The letter of a link of a walk: a slot when the link is in `T`, and the matrix of the link
as a matrix function of the field when it is not. -/
def keepLetter (T : Finset (Link3D M)) (x : Link3D M × Bool) : Letter M :=
  if x.1 ∈ T then Letter.slot x.1 x.2 else Letter.fill fun V ↦ slotRho x.2 (V x.1)

/-- The word of a walk, with the links of `T` in slots. -/
def walkWord (T : Finset (Link3D M)) (g : List (Link3D M × Bool)) : List (Letter M) :=
  g.map (keepLetter T)

theorem keepLetter_mem {T : Finset (Link3D M)} {x : Link3D M × Bool} (h : x.1 ∈ T) :
    keepLetter T x = Letter.slot x.1 x.2 := by
  simp [keepLetter, h]

theorem keepLetter_not_mem {T : Finset (Link3D M)} {x : Link3D M × Bool} (h : x.1 ∉ T) :
    keepLetter T x = Letter.fill fun V ↦ slotRho x.2 (V x.1) := by
  simp [keepLetter, h]

theorem letterVal_keepLetter (T : Finset (Link3D M)) (x : Link3D M × Bool)
    (V : Link3D M → SU2Group) : letterVal (keepLetter T x) V = slotRho x.2 (V x.1) := by
  by_cases h : x.1 ∈ T
  · rw [keepLetter_mem h]
    rfl
  · rw [keepLetter_not_mem h]
    rfl

/-- The word of a walk is the product of the matrices of its links. -/
theorem wordVal_walkWord (T : Finset (Link3D M)) (g : List (Link3D M × Bool))
    (V : Link3D M → SU2Group) :
    wordVal (walkWord T g) V = (g.map fun x ↦ slotRho x.2 (V x.1)).prod := by
  induction g with
  | nil => rfl
  | cons x g ih =>
      rw [List.map_cons, List.prod_cons, ← ih]
      change letterVal (keepLetter T x) V * wordVal (walkWord T g) V =
        slotRho x.2 (V x.1) * wordVal (walkWord T g) V
      rw [letterVal_keepLetter]

open Classical in
/-- The links in the slots of the word of a walk are the links of the walk that are in `T`,
in their order and with their repetitions. -/
theorem slotLinks_walkWord (T : Finset (Link3D M)) (g : List (Link3D M × Bool)) :
    slotLinks (walkWord T g) = (g.map Prod.fst).filter fun e ↦ e ∈ T := by
  induction g with
  | nil => rfl
  | cons x g ih =>
      change slotLinks (keepLetter T x :: walkWord T g) =
        (x.1 :: g.map Prod.fst).filter fun e ↦ e ∈ T
      by_cases h : x.1 ∈ T
      · rw [keepLetter_mem h, slotLinks_slot, ih, List.filter_cons_of_pos (by simpa using h)]
      · rw [keepLetter_not_mem h, slotLinks_fill, ih, List.filter_cons_of_neg (by simpa using h)]

theorem fill_mem_walkWord {T : Finset (Link3D M)} {g : List (Link3D M × Bool)}
    {F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ}
    (h : Letter.fill F ∈ walkWord T g) :
    ∃ x ∈ g, x.1 ∉ T ∧ F = fun V ↦ slotRho x.2 (V x.1) := by
  obtain ⟨x, hx, hxF⟩ := List.mem_map.mp h
  by_cases hT : x.1 ∈ T
  · rw [keepLetter_mem hT] at hxF
    exact nomatch hxF
  · rw [keepLetter_not_mem hT] at hxF
    exact ⟨x, hx, hT, (Letter.fill.inj hxF).symm⟩

open Classical in
/-- **The word of a walk is good** when the links of `T` occur once in the walk. -/
theorem goodOff_walkWord {T : Finset (Link3D M)} {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter fun e ↦ e ∈ T).Nodup) : GoodOff ∅ (walkWord T g) := by
  refine ⟨by rw [slotLinks_walkWord]; exact hnd, fun F hF ↦ ?_⟩
  obtain ⟨x, _, hxT, rfl⟩ := fill_mem_walkWord hF
  refine ⟨?_, fun e he _ V y ↦ ?_⟩
  · have h := letterVal_q (x := Letter.slot x.1 x.2) fun F hF ↦ nomatch hF
    exact ⟨h.1, h.2⟩
  · rw [slotLinks_walkWord] at he
    have heT : e ∈ T := by simpa using (List.mem_filter.mp he).2
    have hne : x.1 ≠ e := fun h ↦ hxT (by rw [h]; exact heT)
    change slotRho x.2 (Function.update V e y x.1) = slotRho x.2 (V x.1)
    rw [Function.update_of_ne hne]

theorem walkWord_append_flatten (T : Finset (Link3D M)) (g : List (Link3D M × Bool))
    (G : List (List (Link3D M × Bool))) :
    walkWord T g ++ (G.map (walkWord T)).flatten = walkWord T (g ++ G.flatten) := by
  change g.map (keepLetter T) ++ (G.map (List.map (keepLetter T))).flatten =
    (g ++ G.flatten).map (keepLetter T)
  rw [List.map_append, List.map_flatten]

end WalkWords

/-! ## Section 5. A family of walks -/

section Walks

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

open Classical in
/-- **A family of walks.** Let `K` bound the words over `T`. For a walk `g` and a list `G` of
walks, each a list of links with directions, such that the links of `T` occur once in the
family, and a continuous `Φ` that does not see the links of `T`: the integral of the product
of the traces of the walks times `Φ`, against the weight of the slice, is at most
`2 ^ length G` times `K` times the integral of `‖Φ‖`. A link off `T` may occur more than once,
and `Φ` may see it. -/
theorem norm_integral_family_le {β K : ℝ} {T : Finset (Link3D M)} (h : WordBound β T K)
    (g : List (Link3D M × Bool)) (G : List (List (Link3D M × Bool)))
    (hnd : (((g ++ G.flatten).map Prod.fst).filter fun e ↦ e ∈ T).Nodup)
    (hT : ∀ e ∈ T, e ∈ (g ++ G.flatten).map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    ‖∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace *
        (G.map fun g' ↦ ((g'.map fun x ↦ slotRho x.2 (V x.1)).prod).trace).prod * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      2 ^ G.length * K *
        ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hgood : GoodOff ∅ (walkWord T g ++ (G.map (walkWord T)).flatten) := by
    rw [walkWord_append_flatten]
    exact goodOff_walkWord hnd
  have hslots : ∀ e, e ∈ slotLinks (walkWord T g ++ (G.map (walkWord T)).flatten) ↔ e ∈ T :=
    fun e ↦ by
      rw [walkWord_append_flatten, slotLinks_walkWord, List.mem_filter]
      constructor
      · rintro ⟨_, h2⟩
        simpa using h2
      · intro h2
        exact ⟨hT e h2, by simpa using h2⟩
  have h1 := wordBound_family h (G.map (walkWord T)) (walkWord T g) hgood hslots Φ hΦc hΦ
  simp only [List.map_map, Function.comp_def, wordVal_walkWord, List.length_map] at h1
  exact h1

open Classical in
/-- **A family of walks through a chain, on the window.** On a slice of even sides at least
three and for `32956/100000 ≤ β ≤ 32957/100000`: for a subset `T` of a chain `U` whose links
occur once in a family of walks `g`, `G`, and a continuous `Φ` that does not see the links of
`T`, the integral of the product of the traces of the walks times `Φ`, against the weight of
the slice, is at most `2 ^ (length G + 1) (27/40) ^ card T` times the integral of `‖Φ‖`. -/
theorem su2_norm_integral_family_chain_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (rank : Link3D M → ℕ) (U : Finset (Link3D M))
    (hnb : ∀ e ∈ U, ((U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e).card ≤ 2)
    {T : Finset (Link3D M)} (hTU : T ⊆ U)
    (g : List (Link3D M × Bool)) (G : List (List (Link3D M × Bool)))
    (hnd : (((g ++ G.flatten).map Prod.fst).filter fun e ↦ e ∈ T).Nodup)
    (hT : ∀ e ∈ T, e ∈ (g ++ G.flatten).map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    ‖∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace *
        (G.map fun g' ↦ ((g'.map fun x ↦ slotRho x.2 (V x.1)).prod).trace).prod * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      2 ^ (G.length + 1) * (27 / 40 : ℝ) ^ T.card *
        ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h := norm_integral_family_le (su2_wordBound_chain hM hM3 hβ1 hβ2 rank U hnb T hTU) g G
    hnd hT hΦc hΦ
  have e : (2 : ℝ) ^ G.length * (2 * (27 / 40 : ℝ) ^ T.card) =
      2 ^ (G.length + 1) * (27 / 40 : ℝ) ^ T.card := by
    rw [pow_succ]
    ring
  rw [e] at h
  exact h

end Walks

end

end Aperanton.FamilyOfTrailsOfSU2OnTheSlice4D
