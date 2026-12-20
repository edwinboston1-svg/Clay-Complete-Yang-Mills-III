/-
  Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D
  A forest of frozen kept links on a box with every side even: fifteen of the forty-eight
  classes of kept links of the `2⁴` torus of parity words, a spanning tree of the sixteen words,
  and the proof that a gauge transformation sets the frozen links of the box to one.
-/
import Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D

set_option linter.style.header false

/-!
# A forest of frozen kept links on an even box, set to one by a gauge transformation

## What it binds
`siteWord`, `siteWord_shift`, `flip`, `coverDir`, `IsCover`, `KeptLink` of root 497;
`shiftSite4D` of root 89; `Fixable`, `kSrc`, `kTgt` of
`Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D`.

## The statement it supplies
`fixable_frozenSet` is the hypothesis `Fixable A` of `su2ColdWindowUpTo_of_krInterdep_fixed` at
`A = frozenSet`.

## What it proves
* `ptab`, `depthW`: the parent table and the depths of a spanning tree of the sixteen parity
  words, with the root `3`; `frozenW`: the fifteen frozen classes of links.
* `frozenW_kept`, `depthW_parent`, `flip_twice`: a frozen class is a class of kept links; the
  parent of a word lies one level above it; two steps in one direction return to the word. Each
  by a decision over the words.
* `frozenSet`, `ownSite`, `shiftSite4D_inj`, `ownSite_tab`, `ends_depth`, `ownSite_inj`: the
  frozen kept links of the box; the end of a frozen link that the link joins to its parent; each
  end of a frozen link is its own end or lies one level above it; two frozen links with the same
  own end are the same link.
* `fixable_frozenSet`: `Fixable frozenSet` on a box with every side even and at least two, with
  the rank of a frozen link the depth of the word of its own end.

## How the forest was found
By a search over the spanning trees of the sixteen words for the smallest largest row of
`Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D`;
the search is kept in `hand_20261210b/krwindow_1219/w187/` (`g3_search.py`, `g6_words.py`).

## From which hypotheses
None beyond those in the statements.

## The domain of the theorems
Boxes with every side even and at least two.
-/

set_option autoImplicit false

namespace Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates
open Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage
open Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D

/-! ## The forest on the parity words -/

/-- **The parent table of the forest.** For every parity word but the root `3`: the direction of
the frozen link that joins the word to its parent, and whether that link leaves the word (`true`)
or enters it (`false`). -/
def ptab : Fin 16 → Option (Fin 4 × Bool) :=
  ![some (2, true), some (1, true), some (1, false), none, some (0, true), some (1, false),
    some (2, true), some (3, false), some (1, false), some (3, true), some (2, true),
    some (3, false), some (0, false), some (2, true), some (1, false), some (2, false)]

/-- The depth of a parity word in the forest. -/
def depthW : Fin 16 → ℕ := ![6, 1, 7, 0, 5, 4, 8, 3, 7, 2, 6, 1, 4, 3, 5, 2]

/-- A frozen class of links: the link that leaves the word `s` in the direction `μ` joins `s`
or its other end to its parent. -/
def frozenW (s : Fin 16) (μ : Fin 4) : Bool :=
  decide (ptab s = some (μ, true)) || decide (ptab (flip s μ) = some (μ, false))

/-- A frozen class is a class of kept links. -/
theorem frozenW_kept : ∀ (s : Fin 16) (μ : Fin 4), frozenW s μ = true → coverDir s ≠ μ := by
  decide +kernel

/-- The parent of a word is one level above it. -/
theorem depthW_parent : ∀ (s : Fin 16) (μ : Fin 4) (b : Bool), ptab s = some (μ, b) →
    depthW (flip s μ) + 1 = depthW s := by
  decide +kernel

/-- Two steps in one direction return to the word. -/
theorem flip_twice : ∀ (s : Fin 16) (μ : Fin 4), flip (flip s μ) μ = s := by
  decide +kernel

/-! ## The forest on the box -/

section Box

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **The frozen kept links of the box**: the kept links of a frozen class. -/
def frozenSet : Finset (KeptLink N) :=
  Finset.univ.filter fun e : KeptLink N ↦ frozenW (siteWord e.1.1) e.1.2 = true

/-- The end of a frozen link that the link joins to its parent. -/
def ownSite (e : KeptLink N) : Site4D N :=
  if ptab (siteWord e.1.1) = some (e.1.2, true) then kSrc e else kTgt e

omit [∀ μ, NeZero (N μ)] in
/-- A step is injective. -/
lemma shiftSite4D_inj {x x' : Site4D N} {μ : Fin 4}
    (h : shiftSite4D x μ = shiftSite4D x' μ) : x = x' := by
  funext i
  have hi := congrFun h i
  unfold shiftSite4D at hi
  by_cases him : i = μ
  · subst him
    rw [Function.update_self, Function.update_self] at hi
    exact add_right_cancel hi
  · rwa [Function.update_of_ne him, Function.update_of_ne him] at hi

/-- The own end of a frozen link, with the entry of the parent table at its word. -/
lemma ownSite_tab (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    {e : KeptLink N} (he : e ∈ frozenSet) :
    (ownSite e = kSrc e ∧ ptab (siteWord (ownSite e)) = some (e.1.2, true)) ∨
      (ownSite e = kTgt e ∧ ptab (siteWord (ownSite e)) = some (e.1.2, false)) := by
  have hf : frozenW (siteWord e.1.1) e.1.2 = true := (Finset.mem_filter.mp he).2
  unfold ownSite
  by_cases h : ptab (siteWord e.1.1) = some (e.1.2, true)
  · rw [ite_eq_left h]
    exact Or.inl ⟨rfl, h⟩
  · rw [ite_eq_right h]
    refine Or.inr ⟨rfl, ?_⟩
    unfold frozenW at hf
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hf
    rcases hf with hf | hf
    · exact absurd hf h
    · change ptab (siteWord (shiftSite4D e.1.1 e.1.2)) = some (e.1.2, false)
      rw [siteWord_shift h2 hE]
      exact hf

/-- Each end of a frozen link is its own end or lies one level above it. -/
lemma ends_depth (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    {e : KeptLink N} (he : e ∈ frozenSet) :
    (kSrc e = ownSite e ∨ depthW (siteWord (kSrc e)) + 1 = depthW (siteWord (ownSite e))) ∧
      (kTgt e = ownSite e ∨ depthW (siteWord (kTgt e)) + 1 = depthW (siteWord (ownSite e))) := by
  have hw : siteWord (kTgt e) = flip (siteWord (kSrc e)) e.1.2 := siteWord_shift h2 hE _ _
  rcases ownSite_tab h2 hE he with ⟨ho, ht⟩ | ⟨ho, ht⟩
  · refine ⟨Or.inl ho.symm, Or.inr ?_⟩
    rw [ho] at ht ⊢
    rw [hw]
    exact depthW_parent _ _ _ ht
  · refine ⟨Or.inr ?_, Or.inl ho.symm⟩
    rw [ho] at ht ⊢
    have h := depthW_parent _ _ _ ht
    rw [hw, flip_twice] at h
    rw [hw]
    exact h

/-- Two frozen links with the same own end are the same link. -/
lemma ownSite_inj (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    {e e' : KeptLink N} (he : e ∈ frozenSet) (he' : e' ∈ frozenSet)
    (h : ownSite e = ownSite e') : e = e' := by
  rcases ownSite_tab h2 hE he with ⟨ho, ht⟩ | ⟨ho, ht⟩ <;>
    rcases ownSite_tab h2 hE he' with ⟨ho', ht'⟩ | ⟨ho', ht'⟩
  · rw [h, ht'] at ht
    have hd : e'.1.2 = e.1.2 := (Prod.mk.inj (Option.some.inj ht)).1
    have hs : e.1.1 = e'.1.1 := (ho.symm.trans h).trans ho'
    exact Subtype.ext (Prod.ext hs hd.symm)
  · rw [h, ht'] at ht
    exact absurd (Prod.mk.inj (Option.some.inj ht)).2 (by decide)
  · rw [h, ht'] at ht
    exact absurd (Prod.mk.inj (Option.some.inj ht)).2 (by decide)
  · rw [h, ht'] at ht
    have hd : e'.1.2 = e.1.2 := (Prod.mk.inj (Option.some.inj ht)).1
    have hs : shiftSite4D e.1.1 e.1.2 = shiftSite4D e'.1.1 e'.1.2 := (ho.symm.trans h).trans ho'
    rw [hd] at hs
    exact Subtype.ext (Prod.ext (shiftSite4D_inj hs) hd.symm)

/-- **THE FROZEN LINKS OF AN EVEN BOX CAN BE SET TO ONE BY A GAUGE TRANSFORMATION.** -/
theorem fixable_frozenSet (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) :
    Fixable (frozenSet (N := N)) := by
  refine ⟨ownSite, fun e ↦ depthW (siteWord (ownSite e)), fun e _ ↦ ?_,
    fun e he e' he' hne hr ↦ ?_⟩
  · have hne : shiftSite4D e.1.1 e.1.2 ≠ e.1.1 :=
      Aperanton.Psychrotes.shiftSite4D_ne_self _ _ (by have := h2 e.1.2; omega)
    unfold ownSite
    by_cases h : ptab (siteWord e.1.1) = some (e.1.2, true)
    · rw [ite_eq_left h]
      exact Or.inl ⟨rfl, hne⟩
    · rw [ite_eq_right h]
      exact Or.inr ⟨rfl, hne.symm⟩
  · have hr' : depthW (siteWord (ownSite e')) ≤ depthW (siteWord (ownSite e)) := hr
    obtain ⟨hs, ht⟩ := ends_depth h2 hE he'
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hs with hs | hs
      · exact hne (ownSite_inj h2 hE he' he (hs.symm.trans h.symm))
      · rw [← h] at hs
        omega
    · rcases ht with ht | ht
      · exact hne (ownSite_inj h2 hE he' he (ht.symm.trans h.symm))
      · rw [← h] at ht
        omega

end Box

end Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D
