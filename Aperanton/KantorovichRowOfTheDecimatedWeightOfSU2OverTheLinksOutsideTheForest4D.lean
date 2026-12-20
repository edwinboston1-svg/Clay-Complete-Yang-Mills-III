/-
  Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D
  The row of the Kantorovich matrix `rowC` of root 1524 over the kept links outside the forest:
  at most `104 (2 k t)² / (1 - 6 (2 k t)²)`, where the row over all kept links is
  `150 (2 k t)² / (1 - 6 (2 k t)²)`. The weight `46` that the forest takes out of every row is
  computed on the parity words.
-/
import Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D
import Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D

set_option linter.style.header false

/-!
# The Kantorovich row of the decimated weight of SU(2) over the links outside the forest

## What it binds
`rowC`, `rowC_row_le` of root 1524; `triPlaq`, `medPlaq`, `inc`, `triPlaq_eq`, `medPlaq_eq`,
`sum_inc_cover`, `sum_reorder`, `siteWord`, `siteWord_shift`, `flip`, `coverDir` of root 497;
`plaqBoundary` of `Aperanton.LinkForceSchwingerDyson4D`; `frozenSet`, `frozenW`, `frozenW_kept`,
`flip_twice` of
`Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D`.

## The statement it supplies
`rowC_free_row_le` is the hypothesis on the rows of `su2ColdWindowUpTo_of_krInterdep_fixed` at the
matrix `rowC` and the set `frozenSet`.

## What it proves
* `fzW`, `cvW`, `phiW`, `tw`, `starW`, `psiW`, `phiCW`, `lbW`: on the parity words, the number of
  frozen links of a plaquette, the sum over the six plaquettes of a link, and the weight that the
  frozen links take out of the row of a link.
* `lbW_ge`: `46 ≤ lbW s l` for every free kept class, by a decision over the sixty-four classes.
* `backSite`, `shift_back`, `back_shift`, `siteWord_back`, `back_ne_self`, `sum_planes`,
  `sum_inc_mul_link`, `inc_site`, `sum_inc_site_mul`, `sum_inc_plaq_word`: a sum over the links
  against the incidence with a plaquette is the sum over its four links; a sum over the plaquettes
  against the incidence with a link is the sum over its six plaquettes, read on the words.
* `sum_frozenSet`, `sum_coverLink`, `sum_ne_add`, `inc_mul_self`, `sum_triPlaq_set`,
  `sum_medPlaq_set`: the two counts of the row of root 497 over a set of kept links.
* `frozen_part_eq`: the part of the row of a kept link that lies on the frozen links is
  `lbW` of its class.
* `rowC_free_row_le`: for a free kept link `x`,
  `∑ y, (if y ∈ frozenSet then 0 else rowC k t x y) ≤ 104 (2 k t)² / (1 - 6 (2 k t)²)`.

## The count on a torus
On a torus of side eight the row of each of the thirty-three free classes was computed link by
link; the values are `92` to `104` and equal `150 - lbW` in every class (`g6_words.py`).

## From which hypotheses
None beyond those in the statements.

## The domain of the theorems
Boxes with every side even and at least two; `6 (2 k t)² < 1`.
-/

set_option autoImplicit false

namespace Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D
open Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D
open Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D

/-! ## The count on the parity words -/

/-- The indicator of a frozen class. -/
def fzW (s : Fin 16) (μ : Fin 4) : ℕ := if frozenW s μ = true then 1 else 0

/-- The indicator of a cover class. -/
def cvW (s : Fin 16) (μ : Fin 4) : ℕ := if coverDir s = μ then 1 else 0

/-- The number of frozen links of the plaquette at the word `s` in the plane `(i, j)`. -/
def phiW (s : Fin 16) (i j : Fin 4) : ℕ :=
  fzW s i + fzW (flip s i) j + fzW (flip s j) i + fzW s j

/-- The two plaquettes of the plane `(i, j)` that hold the link of direction `l` at the word
`s`, when the plane holds `l`. -/
def tw (h : Fin 16 → Fin 4 → Fin 4 → ℕ) (s : Fin 16) (l i j : Fin 4) : ℕ :=
  (if i = l then h s i j + h (flip s j) i j else 0) +
    (if j = l then h s i j + h (flip s i) i j else 0)

/-- The sum of a function of the plaquettes over the six plaquettes of the link of direction
`l` at the word `s`. -/
def starW (h : Fin 16 → Fin 4 → Fin 4 → ℕ) (s : Fin 16) (l : Fin 4) : ℕ :=
  tw h s l 0 1 + tw h s l 0 2 + tw h s l 0 3 + tw h s l 1 2 + tw h s l 1 3 + tw h s l 2 3

/-- The number of frozen links, with multiplicity, in the six plaquettes of a link. -/
def psiW (s : Fin 16) (l : Fin 4) : ℕ := starW phiW s l

/-- `psiW` of the cover link of the plaquette at the word `s` in the plane `(i, j)`. -/
def phiCW (s : Fin 16) (i j : Fin 4) : ℕ :=
  cvW s i * psiW s i + cvW (flip s i) j * psiW (flip s i) j +
    cvW (flip s j) i * psiW (flip s j) i + cvW s j * psiW s j

/-- The weight that the frozen links take out of the row of the link of direction `l` at the
word `s`. -/
def lbW (s : Fin 16) (l : Fin 4) : ℕ := 4 * starW phiW s l + starW phiCW s l

/-- **THE COUNT ON THE WORDS.** From the row of every free kept class the frozen classes take
at least `46` of its `150`. -/
theorem lbW_ge : ∀ (s : Fin 16) (l : Fin 4), coverDir s ≠ l → frozenW s l = false →
    46 ≤ lbW s l := by
  decide +kernel

/-! ## The box -/

section Box

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
/-- The site one step back. -/
def backSite (z : Site4D N) (ν : Fin 4) : Site4D N := Function.update z ν (z ν - 1)

omit [∀ μ, NeZero (N μ)] in
lemma shift_back (z : Site4D N) (ν : Fin 4) : shiftSite4D (backSite z ν) ν = z := by
  funext i
  unfold shiftSite4D backSite
  by_cases h : i = ν
  · subst h
    simp
  · simp [h]

omit [∀ μ, NeZero (N μ)] in
lemma back_shift (z : Site4D N) (ν : Fin 4) : backSite (shiftSite4D z ν) ν = z := by
  funext i
  unfold shiftSite4D backSite
  by_cases h : i = ν
  · subst h
    simp
  · simp [h]

/-- A step back is a step of the `2⁴` torus on the parity words. -/
lemma siteWord_back (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (z : Site4D N) (ν : Fin 4) : siteWord (backSite z ν) = flip (siteWord z) ν := by
  have h := siteWord_shift h2 hE (backSite z ν) ν
  rw [shift_back] at h
  rw [h, flip_twice]

omit [∀ μ, NeZero (N μ)] in
lemma back_ne_self (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (z : Site4D N) (ν : Fin 4) :
    backSite z ν ≠ z := by
  intro h
  have h1 := Aperanton.Psychrotes.shiftSite4D_ne_self (backSite z ν) ν
    (by have := h2 ν; omega)
  rw [shift_back] at h1
  exact h1 h.symm

/-- A sum over the six planes. -/
lemma sum_planes (F : Fin 4 × Fin 4 → ℕ) :
    ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, F pq.1 =
      F (0, 1) + F (0, 2) + F (0, 3) + F (1, 2) + F (1, 3) + F (2, 3) := by
  have hS : (Finset.univ.filter fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [← Finset.sum_subtype (Finset.univ.filter fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2)
    (fun x ↦ by simp) F, hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- **The four links of a plaquette.** A sum over the links against the incidence with a
plaquette is the sum over its four links. -/
lemma sum_inc_mul_link (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (z : Site4D N)
    (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) (g : Link4D N → ℕ) :
    ∑ l : Link4D N, inc l (z, pq) * g l =
      g (z, pq.1.1) + g (shiftSite4D z pq.1.1, pq.1.2) + g (shiftSite4D z pq.1.2, pq.1.1) +
        g (z, pq.1.2) := by
  obtain ⟨⟨μ, ν⟩, hμν⟩ := pq
  have hne : μ ≠ ν := ne_of_lt hμν
  have hxμ : shiftSite4D z μ ≠ z :=
    Aperanton.Psychrotes.shiftSite4D_ne_self z μ (by have := h2 μ; omega)
  have hxν : shiftSite4D z ν ≠ z :=
    Aperanton.Psychrotes.shiftSite4D_ne_self z ν (by have := h2 ν; omega)
  have h12 : ((z, μ) : Link4D N) ≠ (shiftSite4D z μ, ν) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have h13 : ((z, μ) : Link4D N) ≠ (shiftSite4D z ν, μ) :=
    fun h ↦ hxν (Prod.ext_iff.mp h).1.symm
  have h14 : ((z, μ) : Link4D N) ≠ (z, ν) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have h23 : ((shiftSite4D z μ, ν) : Link4D N) ≠ (shiftSite4D z ν, μ) :=
    fun h ↦ hne (Prod.ext_iff.mp h).2.symm
  have h24 : ((shiftSite4D z μ, ν) : Link4D N) ≠ (z, ν) := fun h ↦ hxμ (Prod.ext_iff.mp h).1
  have h34 : ((shiftSite4D z ν, μ) : Link4D N) ≠ (z, ν) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have hn3 : ((shiftSite4D z ν, μ) : Link4D N) ∉ ({(z, ν)} : Finset (Link4D N)) := by
    rw [Finset.mem_singleton]
    exact h34
  have hn2 : ((shiftSite4D z μ, ν) : Link4D N) ∉
      ({(shiftSite4D z ν, μ), (z, ν)} : Finset (Link4D N)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact not_or.mpr ⟨h23, h24⟩
  have hn1 : ((z, μ) : Link4D N) ∉
      ({(shiftSite4D z μ, ν), (shiftSite4D z ν, μ), (z, ν)} : Finset (Link4D N)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact not_or.mpr ⟨h12, not_or.mpr ⟨h13, h14⟩⟩
  have hB : plaqBoundary (N := N) (z, ⟨(μ, ν), hμν⟩) =
      ({(z, μ), (shiftSite4D z μ, ν), (shiftSite4D z ν, μ), (z, ν)} : Finset (Link4D N)) :=
    rfl
  have hsum : ∑ l : Link4D N, inc l (z, ⟨(μ, ν), hμν⟩) * g l =
      ∑ l ∈ plaqBoundary (N := N) (z, ⟨(μ, ν), hμν⟩), g l := by
    unfold inc
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  change _ = g (z, μ) + g (shiftSite4D z μ, ν) + g (shiftSite4D z ν, μ) + g (z, ν)
  rw [hsum, hB, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
    Finset.sum_singleton]
  ring

omit [∀ μ, NeZero (N μ)] in
/-- **The incidence of a link with the plaquette of a plane at a site.** -/
lemma inc_site (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (z z' : Site4D N) (l : Fin 4)
    (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
    inc (z, l) (z', pq) =
      (if pq.1.1 = l then (if z = z' then 1 else 0) +
          (if backSite z pq.1.2 = z' then 1 else 0) else 0) +
        (if pq.1.2 = l then (if z = z' then 1 else 0) +
          (if backSite z pq.1.1 = z' then 1 else 0) else 0) := by
  obtain ⟨⟨μ, ν⟩, hμν⟩ := pq
  have hne : μ ≠ ν := ne_of_lt hμν
  have hb : ∀ κ : Fin 4, z = shiftSite4D z' κ ↔ backSite z κ = z' := fun κ ↦
    ⟨fun h ↦ by rw [h, back_shift], fun h ↦ by rw [← h, shift_back]⟩
  have hbne : ∀ κ : Fin 4, backSite z κ ≠ z := fun κ ↦ back_ne_self h2 z κ
  have hmem : (z, l) ∈ plaqBoundary (N := N) (z', ⟨(μ, ν), hμν⟩) ↔
      (z = z' ∧ l = μ) ∨ (backSite z μ = z' ∧ l = ν) ∨ (backSite z ν = z' ∧ l = μ) ∨
        (z = z' ∧ l = ν) := by
    change (z, l) ∈ ({(z', μ), (shiftSite4D z' μ, ν), (shiftSite4D z' ν, μ), (z', ν)} :
      Finset (Link4D N)) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hb]
  unfold inc
  change (if (z, l) ∈ plaqBoundary (N := N) (z', ⟨(μ, ν), hμν⟩) then 1 else 0) =
    (if μ = l then (if z = z' then 1 else 0) + (if backSite z ν = z' then 1 else 0) else 0) +
      (if ν = l then (if z = z' then 1 else 0) + (if backSite z μ = z' then 1 else 0) else 0)
  by_cases h1 : μ = l
  · have h2' : ν ≠ l := fun h ↦ hne (h1.trans h.symm)
    rw [ite_eq_left h1, ite_eq_right h2', add_zero]
    by_cases a : z = z'
    · have b : backSite z ν ≠ z' := fun hh ↦ hbne ν (hh.trans a.symm)
      rw [ite_eq_left a, ite_eq_right b, ite_eq_left (hmem.mpr (Or.inl ⟨a, h1.symm⟩))]
    · by_cases b : backSite z ν = z'
      · rw [ite_eq_right a, ite_eq_left b,
          ite_eq_left (hmem.mpr (Or.inr (Or.inr (Or.inl ⟨b, h1.symm⟩))))]
      · rw [ite_eq_right a, ite_eq_right b, ite_eq_right]
        rw [hmem]
        rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · exact a h
        · exact h2' h.symm
        · exact b h
        · exact a h
  · rw [ite_eq_right h1, zero_add]
    by_cases h2' : ν = l
    · rw [ite_eq_left h2']
      by_cases a : z = z'
      · have b : backSite z μ ≠ z' := fun hh ↦ hbne μ (hh.trans a.symm)
        rw [ite_eq_left a, ite_eq_right b,
          ite_eq_left (hmem.mpr (Or.inr (Or.inr (Or.inr ⟨a, h2'.symm⟩))))]
      · by_cases b : backSite z μ = z'
        · rw [ite_eq_right a, ite_eq_left b,
            ite_eq_left (hmem.mpr (Or.inr (Or.inl ⟨b, h2'.symm⟩)))]
        · rw [ite_eq_right a, ite_eq_right b, ite_eq_right]
          rw [hmem]
          rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
          · exact h1 h.symm
          · exact b h
          · exact h1 h.symm
          · exact a h
    · rw [ite_eq_right h2', ite_eq_right]
      rw [hmem]
      rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)
      · exact h1 h.symm
      · exact h2' h.symm
      · exact h1 h.symm
      · exact h2' h.symm

/-- A sum over the sites against the incidence of a link with the plaquettes of a plane. -/
lemma sum_inc_site_mul (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (z : Site4D N) (l : Fin 4)
    (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) (H : Site4D N → ℕ) :
    ∑ z' : Site4D N, inc (z, l) (z', pq) * H z' =
      (if pq.1.1 = l then H z + H (backSite z pq.1.2) else 0) +
        (if pq.1.2 = l then H z + H (backSite z pq.1.1) else 0) := by
  have e1 : ∀ w : Site4D N, ∑ z' : Site4D N, (if w = z' then 1 else 0) * H z' = H w :=
    fun w ↦ by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
  by_cases c1 : pq.1.1 = l
  · have c2 : pq.1.2 ≠ l := fun h ↦ absurd (c1.trans h.symm) (ne_of_lt pq.2)
    have hi : ∀ z' : Site4D N, inc (z, l) (z', pq) =
        (if z = z' then 1 else 0) + (if backSite z pq.1.2 = z' then 1 else 0) := fun z' ↦ by
      rw [inc_site h2, ite_eq_left c1, ite_eq_right c2, add_zero]
    rw [ite_eq_left c1, ite_eq_right c2, add_zero]
    simp only [hi, add_mul]
    rw [Finset.sum_add_distrib, e1, e1]
  · rw [ite_eq_right c1, zero_add]
    by_cases c2 : pq.1.2 = l
    · have hi : ∀ z' : Site4D N, inc (z, l) (z', pq) =
          (if z = z' then 1 else 0) + (if backSite z pq.1.1 = z' then 1 else 0) := fun z' ↦ by
        rw [inc_site h2, ite_eq_right c1, ite_eq_left c2, zero_add]
      rw [ite_eq_left c2]
      simp only [hi, add_mul]
      rw [Finset.sum_add_distrib, e1, e1]
    · have hi : ∀ z' : Site4D N, inc (z, l) (z', pq) = 0 := fun z' ↦ by
        rw [inc_site h2, ite_eq_right c1, ite_eq_right c2]
      rw [ite_eq_right c2]
      simp only [hi, zero_mul, Finset.sum_const_zero]

/-- **THE SIX PLAQUETTES OF A LINK, ON THE WORDS.** A sum over the plaquettes, against the
incidence with a link, of a function that depends on the plaquette through the parity word of
its site and its plane, is the sum on the words. -/
theorem sum_inc_plaq_word (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (hw : Fin 16 → Fin 4 → Fin 4 → ℕ) (H : Plaquette4D N → ℕ)
    (hH : ∀ (z : Site4D N) (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}),
      H (z, pq) = hw (siteWord z) pq.1.1 pq.1.2)
    (z : Site4D N) (l : Fin 4) :
    ∑ p : Plaquette4D N, inc (z, l) p * H p = starW hw (siteWord z) l := by
  have hs : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      ∑ z' : Site4D N, inc (z, l) (z', pq) * H (z', pq) =
        tw hw (siteWord z) l pq.1.1 pq.1.2 := fun pq ↦ by
    rw [sum_inc_site_mul h2 z l pq (fun z' ↦ H (z', pq))]
    simp only [hH, siteWord_back h2 hE]
    rfl
  calc ∑ p : Plaquette4D N, inc (z, l) p * H p
      = ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, ∑ z' : Site4D N,
          inc (z, l) (z', pq) * H (z', pq) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, tw hw (siteWord z) l pq.1.1 pq.1.2 :=
        Finset.sum_congr rfl fun pq _ ↦ hs pq
    _ = starW hw (siteWord z) l := sum_planes (fun pq ↦ tw hw (siteWord z) l pq.1 pq.2)

/-! ## Sums over the frozen links and over the cover links -/

/-- A sum over the frozen links is the sum over all links against the indicator. -/
lemma sum_frozenSet (G : Link4D N → ℕ) :
    ∑ y ∈ frozenSet (N := N), G y.1 = ∑ l : Link4D N, G l * fzW (siteWord l.1) l.2 := by
  have hcov : ∑ a : CoverLink N, G a.1 * fzW (siteWord a.1.1) a.1.2 = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      have hz : fzW (siteWord a.1.1) a.1.2 = 0 :=
        ite_eq_right fun hf ↦ frozenW_kept _ _ hf a.2
      rw [hz, mul_zero]
  have hsplit : (∑ a : CoverLink N, G a.1 * fzW (siteWord a.1.1) a.1.2) +
      ∑ y : KeptLink N, G y.1 * fzW (siteWord y.1.1) y.1.2 =
        ∑ l : Link4D N, G l * fzW (siteWord l.1) l.2 :=
    Fintype.sum_subtype_add_sum_subtype (fun e : Link4D N ↦ IsCover e)
      (fun l ↦ G l * fzW (siteWord l.1) l.2)
  rw [← hsplit, hcov, zero_add]
  unfold frozenSet
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  unfold fzW
  split_ifs <;> simp

/-- A sum over the cover links is the sum over all links against the indicator. -/
lemma sum_coverLink (F : Link4D N → ℕ) :
    ∑ a : CoverLink N, F a.1 = ∑ l : Link4D N, cvW (siteWord l.1) l.2 * F l := by
  have hk : ∑ y : KeptLink N, cvW (siteWord y.1.1) y.1.2 * F y.1 = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      have hz : cvW (siteWord y.1.1) y.1.2 = 0 := ite_eq_right y.2
      rw [hz, zero_mul]
  have hc : ∑ a : CoverLink N, cvW (siteWord a.1.1) a.1.2 * F a.1 = ∑ a : CoverLink N, F a.1 :=
    Finset.sum_congr rfl fun a _ ↦ by
      have ho : cvW (siteWord a.1.1) a.1.2 = 1 := ite_eq_left a.2
      rw [ho, one_mul]
  have hsplit : (∑ a : CoverLink N, cvW (siteWord a.1.1) a.1.2 * F a.1) +
      ∑ y : KeptLink N, cvW (siteWord y.1.1) y.1.2 * F y.1 =
        ∑ l : Link4D N, cvW (siteWord l.1) l.2 * F l :=
    Fintype.sum_subtype_add_sum_subtype (fun e : Link4D N ↦ IsCover e)
      (fun l ↦ cvW (siteWord l.1) l.2 * F l)
  rw [← hsplit, hk, add_zero, hc]

/-! ## The two counts of the row over a set of kept links -/

/-- A sum splits into its term at `p` and the sum over the others. -/
lemma sum_ne_add {γ : Type*} [Fintype γ] [DecidableEq γ] (p : γ) (f : γ → ℕ) :
    ∑ q : γ, (if p ≠ q then 1 else 0) * f q + f p = ∑ q : γ, f q := by
  have h : ∀ q : γ, (if p ≠ q then 1 else 0) * f q + (if p = q then f q else 0) = f q :=
    fun q ↦ by
      by_cases hq : p = q <;> simp [hq]
  calc ∑ q : γ, (if p ≠ q then 1 else 0) * f q + f p
      = ∑ q : γ, (if p ≠ q then 1 else 0) * f q + ∑ q : γ, (if p = q then f q else 0) := by
        rw [Finset.sum_ite_eq]
        simp
    _ = ∑ q : γ, ((if p ≠ q then 1 else 0) * f q + (if p = q then f q else 0)) :=
        Finset.sum_add_distrib.symm
    _ = ∑ q : γ, f q := Finset.sum_congr rfl fun q _ ↦ h q

omit [∀ μ, NeZero (N μ)] in
lemma inc_mul_self (e : Link4D N) (p : Plaquette4D N) : inc e p * inc e p = inc e p := by
  unfold inc
  split_ifs <;> simp

/-- **The first count over a set of kept links.** -/
lemma sum_triPlaq_set (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (A : Finset (KeptLink N)) (x : Link4D N) :
    ∑ y ∈ A, ∑ a : CoverLink N, triPlaq a.1 x y.1 =
      ∑ p : Plaquette4D N, inc x p * ∑ y ∈ A, inc y.1 p := by
  calc ∑ y ∈ A, ∑ a : CoverLink N, triPlaq a.1 x y.1
      = ∑ y ∈ A, ∑ a : CoverLink N, ∑ p : Plaquette4D N, inc a.1 p * inc x p * inc y.1 p :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun a _ ↦ triPlaq_eq _ _ _
    _ = ∑ y ∈ A, ∑ p : Plaquette4D N, ∑ a : CoverLink N, inc a.1 p * inc x p * inc y.1 p :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    _ = ∑ p : Plaquette4D N, ∑ y ∈ A, ∑ a : CoverLink N, inc a.1 p * inc x p * inc y.1 p :=
        Finset.sum_comm
    _ = ∑ p : Plaquette4D N, inc x p * ∑ y ∈ A, inc y.1 p :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul, sum_inc_cover h2 hE p, one_mul]

/-- **The second count over a set of kept links**, with the first. -/
lemma sum_medPlaq_set (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (A : Finset (KeptLink N)) (x : Link4D N) :
    ∑ y ∈ A, ∑ a : CoverLink N, medPlaq a.1 x y.1 +
        ∑ p : Plaquette4D N, inc x p * ∑ y ∈ A, inc y.1 p =
      ∑ p : Plaquette4D N, inc x p * ∑ a : CoverLink N, inc a.1 p *
        ∑ q : Plaquette4D N, inc a.1 q * ∑ y ∈ A, inc y.1 q := by
  have hM : ∑ y ∈ A, ∑ a : CoverLink N, medPlaq a.1 x y.1 =
      ∑ p : Plaquette4D N, ∑ a : CoverLink N, ∑ q : Plaquette4D N,
        (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * ∑ y ∈ A, inc y.1 q := by
    calc ∑ y ∈ A, ∑ a : CoverLink N, medPlaq a.1 x y.1
        = ∑ y ∈ A, ∑ a : CoverLink N, ∑ p : Plaquette4D N, ∑ q : Plaquette4D N,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * inc y.1 q :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun a _ ↦ medPlaq_eq _ _ _
      _ = ∑ p : Plaquette4D N, ∑ a : CoverLink N, ∑ q : Plaquette4D N, ∑ y ∈ A,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * inc y.1 q :=
          sum_reorder _ _ _ _ fun (p : Plaquette4D N) (a : CoverLink N) (q : Plaquette4D N)
            (y : KeptLink N) ↦
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * inc y.1 q
      _ = ∑ p : Plaquette4D N, ∑ a : CoverLink N, ∑ q : Plaquette4D N,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * ∑ y ∈ A, inc y.1 q :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum]
  have hp : ∀ p : Plaquette4D N,
      (∑ a : CoverLink N, ∑ q : Plaquette4D N,
          (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * ∑ y ∈ A, inc y.1 q) +
        inc x p * ∑ y ∈ A, inc y.1 p =
      inc x p * ∑ a : CoverLink N, inc a.1 p *
        ∑ q : Plaquette4D N, inc a.1 q * ∑ y ∈ A, inc y.1 q := fun p ↦ by
    have ha : ∀ a : CoverLink N,
        (∑ q : Plaquette4D N,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * ∑ y ∈ A, inc y.1 q) +
          inc x p * (inc a.1 p * ∑ y ∈ A, inc y.1 p) =
        inc x p * (inc a.1 p * ∑ q : Plaquette4D N, inc a.1 q * ∑ y ∈ A, inc y.1 q) :=
      fun a ↦ by
        have hsplit : ∑ q : Plaquette4D N,
            (if p ≠ q then 1 else 0) * (inc a.1 q * ∑ y ∈ A, inc y.1 q) +
              inc a.1 p * ∑ y ∈ A, inc y.1 p =
            ∑ q : Plaquette4D N, inc a.1 q * ∑ y ∈ A, inc y.1 q :=
          sum_ne_add p (fun q ↦ inc a.1 q * ∑ y ∈ A, inc y.1 q)
        have h1 : ∑ q : Plaquette4D N,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * ∑ y ∈ A, inc y.1 q =
            inc x p * inc a.1 p * ∑ q : Plaquette4D N,
              (if p ≠ q then 1 else 0) * (inc a.1 q * ∑ y ∈ A, inc y.1 q) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
        have hsq := inc_mul_self a.1 p
        rw [h1, ← hsplit]
        generalize (∑ q : Plaquette4D N,
          (if p ≠ q then 1 else 0) * (inc a.1 q * ∑ y ∈ A, inc y.1 q)) = S
        generalize (∑ y ∈ A, inc y.1 p) = w
        have e : inc x p * (inc a.1 p * (S + inc a.1 p * w)) =
            inc x p * inc a.1 p * S + inc x p * (inc a.1 p * inc a.1 p * w) := by ring
        rw [e, hsq]
    calc (∑ a : CoverLink N, ∑ q : Plaquette4D N,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * ∑ y ∈ A, inc y.1 q) +
          inc x p * ∑ y ∈ A, inc y.1 p
        = (∑ a : CoverLink N, ∑ q : Plaquette4D N,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * ∑ y ∈ A, inc y.1 q) +
          ∑ a : CoverLink N, inc x p * (inc a.1 p * ∑ y ∈ A, inc y.1 p) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, sum_inc_cover h2 hE p, one_mul]
      _ = ∑ a : CoverLink N, ((∑ q : Plaquette4D N,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x p * ∑ y ∈ A, inc y.1 q) +
          inc x p * (inc a.1 p * ∑ y ∈ A, inc y.1 p)) := Finset.sum_add_distrib.symm
      _ = ∑ a : CoverLink N,
            inc x p * (inc a.1 p * ∑ q : Plaquette4D N, inc a.1 q * ∑ y ∈ A, inc y.1 q) :=
          Finset.sum_congr rfl fun a _ ↦ ha a
      _ = inc x p * ∑ a : CoverLink N, inc a.1 p *
            ∑ q : Plaquette4D N, inc a.1 q * ∑ y ∈ A, inc y.1 q := by
          rw [Finset.mul_sum]
  rw [hM, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ hp p

/-! ## The frozen part of a row, and the row over the free links -/

/-- **THE FROZEN PART OF THE ROW OF A KEPT LINK, ON THE WORDS.** -/
theorem frozen_part_eq (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : KeptLink N) :
    ∑ y ∈ frozenSet (N := N), (5 * ∑ a : CoverLink N, triPlaq a.1 x.1 y.1 +
        ∑ a : CoverLink N, medPlaq a.1 x.1 y.1) =
      lbW (siteWord x.1.1) x.1.2 := by
  have hφ : ∀ (z : Site4D N) (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}),
      ∑ y ∈ frozenSet (N := N), inc y.1 (z, pq) = phiW (siteWord z) pq.1.1 pq.1.2 :=
    fun z pq ↦ by
      have e1 : ∑ y ∈ frozenSet (N := N), inc y.1 (z, pq) =
          ∑ l : Link4D N, inc l (z, pq) * fzW (siteWord l.1) l.2 :=
        sum_frozenSet (fun l ↦ inc l (z, pq))
      have e2 : ∑ l : Link4D N, inc l (z, pq) * fzW (siteWord l.1) l.2 =
          fzW (siteWord z) pq.1.1 + fzW (siteWord (shiftSite4D z pq.1.1)) pq.1.2 +
            fzW (siteWord (shiftSite4D z pq.1.2)) pq.1.1 + fzW (siteWord z) pq.1.2 :=
        sum_inc_mul_link h2 z pq (fun l ↦ fzW (siteWord l.1) l.2)
      rw [e1, e2, siteWord_shift h2 hE, siteWord_shift h2 hE]
      rfl
  have hΨ : ∀ l' : Link4D N,
      ∑ q : Plaquette4D N, inc l' q * ∑ y ∈ frozenSet (N := N), inc y.1 q =
        psiW (siteWord l'.1) l'.2 := fun l' ↦
    sum_inc_plaq_word h2 hE phiW (fun q ↦ ∑ y ∈ frozenSet (N := N), inc y.1 q) hφ l'.1 l'.2
  have hΦ : ∀ (z : Site4D N) (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}),
      ∑ a : CoverLink N, inc a.1 (z, pq) *
          ∑ q : Plaquette4D N, inc a.1 q * ∑ y ∈ frozenSet (N := N), inc y.1 q =
        phiCW (siteWord z) pq.1.1 pq.1.2 := fun z pq ↦ by
    have e0 : ∑ a : CoverLink N, inc a.1 (z, pq) *
          ∑ q : Plaquette4D N, inc a.1 q * ∑ y ∈ frozenSet (N := N), inc y.1 q =
        ∑ a : CoverLink N, inc a.1 (z, pq) * psiW (siteWord a.1.1) a.1.2 :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hΨ a.1]
    have e1 : ∑ a : CoverLink N, inc a.1 (z, pq) * psiW (siteWord a.1.1) a.1.2 =
        ∑ l : Link4D N, cvW (siteWord l.1) l.2 * (inc l (z, pq) * psiW (siteWord l.1) l.2) :=
      sum_coverLink (fun l ↦ inc l (z, pq) * psiW (siteWord l.1) l.2)
    have e2 : ∑ l : Link4D N, cvW (siteWord l.1) l.2 *
          (inc l (z, pq) * psiW (siteWord l.1) l.2) =
        ∑ l : Link4D N, inc l (z, pq) * (cvW (siteWord l.1) l.2 * psiW (siteWord l.1) l.2) :=
      Finset.sum_congr rfl fun l _ ↦ by ring
    have e3 : ∑ l : Link4D N, inc l (z, pq) * (cvW (siteWord l.1) l.2 * psiW (siteWord l.1) l.2) =
        cvW (siteWord z) pq.1.1 * psiW (siteWord z) pq.1.1 +
          cvW (siteWord (shiftSite4D z pq.1.1)) pq.1.2 *
            psiW (siteWord (shiftSite4D z pq.1.1)) pq.1.2 +
          cvW (siteWord (shiftSite4D z pq.1.2)) pq.1.1 *
            psiW (siteWord (shiftSite4D z pq.1.2)) pq.1.1 +
          cvW (siteWord z) pq.1.2 * psiW (siteWord z) pq.1.2 :=
      sum_inc_mul_link h2 z pq (fun l ↦ cvW (siteWord l.1) l.2 * psiW (siteWord l.1) l.2)
    rw [e0, e1, e2, e3, siteWord_shift h2 hE, siteWord_shift h2 hE]
    rfl
  have hT : ∑ y ∈ frozenSet (N := N), ∑ a : CoverLink N, triPlaq a.1 x.1 y.1 =
      starW phiW (siteWord x.1.1) x.1.2 := by
    rw [sum_triPlaq_set h2 hE]
    exact sum_inc_plaq_word h2 hE phiW (fun q ↦ ∑ y ∈ frozenSet (N := N), inc y.1 q) hφ
      x.1.1 x.1.2
  have hMS : ∑ y ∈ frozenSet (N := N), ∑ a : CoverLink N, medPlaq a.1 x.1 y.1 +
      starW phiW (siteWord x.1.1) x.1.2 = starW phiCW (siteWord x.1.1) x.1.2 := by
    rw [← hT, sum_triPlaq_set h2 hE, sum_medPlaq_set h2 hE]
    exact sum_inc_plaq_word h2 hE phiCW
      (fun p ↦ ∑ a : CoverLink N, inc a.1 p *
        ∑ q : Plaquette4D N, inc a.1 q * ∑ y ∈ frozenSet (N := N), inc y.1 q) hΦ x.1.1 x.1.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold lbW
  omega

/-- **THE ROW OVER THE FREE LINKS.** On an even box, the row sum of the matrix of the decimated
weight at a free kept link, taken over the free kept links, is at most
`104 (2 k t)² / (1 - 6 (2 k t)²)`. -/
theorem rowC_free_row_le (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    {k t : ℝ} (h6 : 6 * (2 * k * t) ^ 2 < 1) (x : KeptLink N)
    (hx : x ∉ frozenSet (N := N)) :
    ∑ y : KeptLink N, (if y ∈ frozenSet (N := N) then 0 else rowC k t x y) ≤
      104 * (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) := by
  have hpos : 0 < 1 - 6 * (2 * k * t) ^ 2 := by linarith
  have hcoef : 0 ≤ (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) :=
    div_nonneg (sq_nonneg _) hpos.le
  have htot := rowC_row_le h2 hE h6 x
  have hA : ∑ y ∈ frozenSet (N := N), rowC k t x y =
      (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) *
        ((lbW (siteWord x.1.1) x.1.2 : ℕ) : ℝ) := by
    rw [← frozen_part_eq h2 hE x, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : ¬ x = y := fun h ↦ hx (h ▸ hy)
    unfold rowC
    rw [ite_eq_right hxy]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hsplit : ∑ y : KeptLink N, rowC k t x y =
      ∑ y : KeptLink N, (if y ∈ frozenSet (N := N) then 0 else rowC k t x y) +
        ∑ y ∈ frozenSet (N := N), rowC k t x y := by
    have h1 : ∑ y ∈ frozenSet (N := N), rowC k t x y =
        ∑ y : KeptLink N, (if y ∈ frozenSet (N := N) then rowC k t x y else 0) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  have hlb : (46 : ℝ) ≤ ((lbW (siteWord x.1.1) x.1.2 : ℕ) : ℝ) := by
    have hfz : frozenW (siteWord x.1.1) x.1.2 = false := by
      cases hb : frozenW (siteWord x.1.1) x.1.2
      · rfl
      · have hmem : x ∈ frozenSet (N := N) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hb⟩
        exact absurd hmem hx
    exact_mod_cast lbW_ge _ _ x.2 hfz
  have h46 := mul_le_mul_of_nonneg_left hlb hcoef
  rw [hsplit, hA] at htot
  have e104 : 104 * (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) =
      (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) * 150 -
        (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) * 46 := by ring
  have e150 : 150 * (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) =
      (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) * 150 := by ring
  linarith

end Box

end Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D
