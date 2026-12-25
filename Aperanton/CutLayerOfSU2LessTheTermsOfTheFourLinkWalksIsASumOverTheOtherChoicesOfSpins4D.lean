/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SectorsOfTheClosedWalksOfFourLinksInTheSpinExpansionOfTheLayerOfSU24D
import Aperanton.CentredQuantityOfTheLayerOfSU2AtATimeCouplingFromARaisedTimeCoupling4D

/-!
# The layer of SU(2) cut at a spin, less the terms of the closed walks of four links, is the sum
# over the other choices of spins

WHAT IT BINDS. `cutL N κ V W`, the layer of Wilson's weight cut at a spin over the mean of the
weight, with its expansion `cutL_eq_sum` over the index set `Idx M N` (a spin on every link, an
entry on every link, the real or the imaginary part), the coefficients `cf κ i` and the functions
`ft i` of one slice (root 2261); the sectors of the closed walks of four links (root 2458); the
family `walkFam` of the characters of the 192 squares and the 48 lines of the slice of side four
with the coefficients `walkCoef` (root 2356).

WHAT IT PROVES, on the slice of side four.
* `sqLinks p`, `lnLinks ℓ`, `walkLinks w`: the four links of a square, of a line, of a walk of
  the family. `sqLinks_injective`, `sq_ne_line`, `lnLinks_injective`, `walkLinks_injective`: TWO
  WALKS OF THE FAMILY WITH THE SAME LINKS ARE ONE WALK.
* `walkJ N w`: the choice of spins of a walk, the spin one half on its four links and the spin
  zero on every other link; `walkJ_injective`.
* `prod_cutCoef_of_four`: the coefficient of such a choice is `(2 t)⁴`, `t` the level of the
  spin one half. `blockOf κ N J V W`: the part of the expansion of one choice `J`;
  `blockOf_eq`: it is the coefficient of the choice times the mean over the gauge members of the
  product of the characters of the spins at the links. `blockOf_walk`: THE PART OF THE CHOICE OF A
  WALK IS THE TERM OF THE WALK, `walkCoef κ w * (walkFam w V * walkFam w W)`.
* `restCoef κ N i`: the coefficient of an index in the rest, zero at the choices of the 240
  walks (the range of `walkJ N`) and `cf κ i` at every other; `restCoef_nonneg`;
  `restBlockOf κ N J V W`, the part of the rest of one choice, zero at the choice of a walk and
  the part of the expansion at every other.
* `cutL_eq_walks_add_rest`: THE SPLIT. `cutL (N + 1) κ V W` is the sum over the 240 walks of
  `walkCoef κ w * (walkFam w V * walkFam w W)` plus the sum over all indices of
  `restCoef κ N i * (ft i V * ft i W)`.

THE PROOF. The sum over the indices is the sum over the choices of the parts; the choices of the
walks are 240 different choices, their parts are the terms of the walks by the sectors of root
2458 and the coefficient `(2 t)⁴ / 16 = t⁴`, and on them the coefficient of the rest is zero: the
sum over the walks of their terms is the sum over all choices of the part less the part of the
rest (`Fintype.sum_of_injective`).

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: none enters; the coefficients of the rest are
those of the expansion, products over the links of `(m + 1)` times the level of the spin `m / 2`.

THE FIELD IT WORKS TOWARDS. The hypothesis `hrest` of the second rung of SU(2) (root 2405): the
layer less its level times the terms of the 240 walks is the limit of the sums over the other
choices with coefficients that are not negative, a form whose centred form is a sum over the
pairs of choices of squares of covariances (roots 2015, 2430).

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.CutLayerLessTheFourLinkWalks4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinLevel)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (cutCoef cutCoef_zero cutL linkArg)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2
open Aperanton.SectorsOfTheFourLinkWalks4D
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (WalkIdx walkFam walkCoef sqChar lineChar
  lineSite)
open Aperanton.CentredQuantityAtARaisedTimeCoupling4D (cf_nonneg)

noncomputable section

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The links of the closed walks of four links -/

open Classical in
/-- The four links of a square of the slice of side four. -/
def sqLinks (p : Plaquette3D M4) : Finset (Link3D M4) :=
  {(p.1, p.2.1.1), (shiftSite3D p.1 p.2.1.1, p.2.1.2), (shiftSite3D p.1 p.2.1.2, p.2.1.1),
    (p.1, p.2.1.2)}

open Classical in
/-- The four links of a line of four steps of the slice of side four. -/
def lnLinks (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) : Finset (Link3D M4) :=
  {(lineSite ℓ.1 ℓ.2.1 ℓ.2.2, ℓ.1), (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1, ℓ.1),
    (shiftSite3D (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1) ℓ.1, ℓ.1),
    (shiftSite3D (shiftSite3D (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1) ℓ.1) ℓ.1, ℓ.1)}

/-- The links of a closed walk of four links of the family. -/
def walkLinks : WalkIdx → Finset (Link3D M4) := Sum.elim sqLinks lnLinks

theorem walkLinks_inl (p : Plaquette3D M4) : walkLinks (Sum.inl p) = sqLinks p := rfl

theorem walkLinks_inr (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) :
    walkLinks (Sum.inr ℓ) = lnLinks ℓ := rfl

theorem mem_sqLinks {p : Plaquette3D M4} {e : Link3D M4} :
    e ∈ sqLinks p ↔ e = (p.1, p.2.1.1) ∨ e = (shiftSite3D p.1 p.2.1.1, p.2.1.2) ∨
      e = (shiftSite3D p.1 p.2.1.2, p.2.1.1) ∨ e = (p.1, p.2.1.2) := by
  unfold sqLinks
  simp only [Finset.mem_insert, Finset.mem_singleton]

theorem mem_lnLinks {ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)} {e : Link3D M4} :
    e ∈ lnLinks ℓ ↔ e = (lineSite ℓ.1 ℓ.2.1 ℓ.2.2, ℓ.1) ∨
      e = (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1, ℓ.1) ∨
      e = (shiftSite3D (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1) ℓ.1, ℓ.1) ∨
      e = (shiftSite3D (shiftSite3D (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1) ℓ.1) ℓ.1,
        ℓ.1) := by
  unfold lnLinks
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- A link of a line has the direction of the line. -/
theorem snd_of_mem_lnLinks {ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)} {e : Link3D M4}
    (h : e ∈ lnLinks ℓ) : e.2 = ℓ.1 := by
  rw [mem_lnLinks] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- The site of a link of a line has the coordinates of the line across its direction. -/
theorem fst_apply_of_mem_lnLinks {ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)} {e : Link3D M4}
    (h : e ∈ lnLinks ℓ) {c : Fin 3} (hc : c ≠ ℓ.1) :
    e.1 c = lineSite ℓ.1 ℓ.2.1 ℓ.2.2 c := by
  rw [mem_lnLinks] at h
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact shift_apply_of_ne _ hc
  · exact (shift_apply_of_ne _ hc).trans (shift_apply_of_ne _ hc)
  · exact ((shift_apply_of_ne _ hc).trans (shift_apply_of_ne _ hc)).trans
      (shift_apply_of_ne _ hc)

theorem fin3_add_one_ne : ∀ a : Fin 3, a + 1 ≠ a := by decide

theorem fin3_add_two_ne : ∀ a : Fin 3, a + 2 ≠ a := by decide

theorem fin3_add_two_ne_add_one : ∀ a : Fin 3, a + 2 ≠ a + 1 := by decide

theorem lineSite_add_one (a : Fin 3) (u v : ZMod (2 * 2)) : lineSite a u v (a + 1) = u := by
  have h1 : a + 1 ≠ a := fin3_add_one_ne a
  simp only [lineSite, ite_eq_right h1, ite_true]

theorem lineSite_add_two (a : Fin 3) (u v : ZMod (2 * 2)) : lineSite a u v (a + 2) = v := by
  have h2 : a + 2 ≠ a := fin3_add_two_ne a
  have h3 : a + 2 ≠ a + 1 := fin3_add_two_ne_add_one a
  simp only [lineSite, ite_eq_right h2, ite_eq_right h3]

/-- **Two squares with the same four links are one square.** -/
theorem sqLinks_injective {p p' : Plaquette3D M4}
    (h : ∀ e : Link3D M4, e ∈ sqLinks p ↔ e ∈ sqLinks p') : p = p' := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  obtain ⟨x', ⟨⟨a', b'⟩, hab'⟩⟩ := p'
  have hab0 : a < b := hab
  have hab0' : a' < b' := hab'
  have m1 := (h (x, a)).mp (mem_sqLinks.mpr (Or.inl rfl))
  have m4 := (h (x, b)).mp (mem_sqLinks.mpr (Or.inr (Or.inr (Or.inr rfl))))
  rw [mem_sqLinks] at m1 m4
  simp only [Prod.mk.injEq] at m1 m4
  have da : a = a' ∨ a = b' := by
    rcases m1 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact Or.inl e
    · exact Or.inr e
    · exact Or.inl e
    · exact Or.inr e
  have db : b = a' ∨ b = b' := by
    rcases m4 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact Or.inl e
    · exact Or.inr e
    · exact Or.inl e
    · exact Or.inr e
  have ha : a = a' := by
    rcases da with e | e
    · exact e
    · rcases db with f | f
      · exact absurd hab0 (by rw [e, f]; exact lt_asymm hab0')
      · exact absurd hab0 (by rw [e, f]; exact lt_irrefl _)
  have hb : b = b' := by
    rcases db with f | f
    · exact absurd hab0 (by rw [ha, f]; exact lt_irrefl _)
    · exact f
  have hx : x = x' := by
    rcases m1 with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩
    · exact e
    · exact absurd (e.trans hb.symm) (ne_of_lt hab0)
    · rcases m4 with ⟨-, f⟩ | ⟨f, -⟩ | ⟨-, f⟩ | ⟨f, -⟩
      · exact absurd (ha.trans f.symm) (ne_of_lt hab0)
      · exact absurd (f.symm.trans e)
          (square_sites (M := M4) (fun _ ↦ by norm_num) x' (ne_of_lt hab0')).2.2.2.2.1
      · exact absurd (ha.trans f.symm) (ne_of_lt hab0)
      · exact f
    · exact absurd (e.trans hb.symm) (ne_of_lt hab0)
  subst ha hb hx
  rfl

/-- A square and a line do not have the same links. -/
theorem sq_ne_line (p : Plaquette3D M4) (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) :
    ¬ ∀ e : Link3D M4, e ∈ sqLinks p ↔ e ∈ lnLinks ℓ := by
  intro h
  have m1 := (h (p.1, p.2.1.1)).mp (mem_sqLinks.mpr (Or.inl rfl))
  have m4 := (h (p.1, p.2.1.2)).mp (mem_sqLinks.mpr (Or.inr (Or.inr (Or.inr rfl))))
  have e1 : p.2.1.1 = ℓ.1 := snd_of_mem_lnLinks m1
  have e4 : p.2.1.2 = ℓ.1 := snd_of_mem_lnLinks m4
  exact ne_of_lt p.2.2 (e1.trans e4.symm)

/-- **Two lines with the same four links are one line.** -/
theorem lnLinks_injective {ℓ ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)}
    (h : ∀ e : Link3D M4, e ∈ lnLinks ℓ ↔ e ∈ lnLinks ℓ') : ℓ = ℓ' := by
  obtain ⟨a, u, v⟩ := ℓ
  obtain ⟨a', u', v'⟩ := ℓ'
  have m := (h (lineSite a u v, a)).mp (mem_lnLinks.mpr (Or.inl rfl))
  have ha : a = a' := snd_of_mem_lnLinks m
  subst ha
  have e1 : lineSite a u v (a + 1) = lineSite a u' v' (a + 1) :=
    fst_apply_of_mem_lnLinks m (fin3_add_one_ne a)
  have e2 : lineSite a u v (a + 2) = lineSite a u' v' (a + 2) :=
    fst_apply_of_mem_lnLinks m (fin3_add_two_ne a)
  rw [lineSite_add_one, lineSite_add_one] at e1
  rw [lineSite_add_two, lineSite_add_two] at e2
  rw [e1, e2]

/-- **Two walks of the family with the same links are one walk.** -/
theorem walkLinks_injective {w w' : WalkIdx}
    (h : ∀ e : Link3D M4, e ∈ walkLinks w ↔ e ∈ walkLinks w') : w = w' := by
  cases w with
  | inl p =>
    cases w' with
    | inl p' =>
      simp only [walkLinks_inl] at h
      exact congrArg Sum.inl (sqLinks_injective h)
    | inr ℓ' =>
      simp only [walkLinks_inl, walkLinks_inr] at h
      exact absurd h (sq_ne_line p ℓ')
  | inr ℓ =>
    cases w' with
    | inl p' =>
      simp only [walkLinks_inl, walkLinks_inr] at h
      exact absurd (fun e ↦ (h e).symm) (sq_ne_line p' ℓ)
    | inr ℓ' =>
      simp only [walkLinks_inr] at h
      exact congrArg Sum.inr (lnLinks_injective h)

/-! ## Section 2. The choice of spins of a walk -/

open Classical in
/-- The choice of spins of a closed walk of four links: the spin one half on its four links and
the spin zero on every other link. -/
def walkJ (N : ℕ) (w : WalkIdx) (e : Link3D M4) : Fin (N + 1 + 1) :=
  if e ∈ walkLinks w then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem walkJ_val_of_mem {N : ℕ} {w : WalkIdx} {e : Link3D M4} (h : e ∈ walkLinks w) :
    ((walkJ N w e : Fin (N + 1 + 1)) : ℕ) = 1 := by
  have e1 : walkJ N w e = (⟨1, by omega⟩ : Fin (N + 1 + 1)) := by
    unfold walkJ
    exact ite_eq_left h
  exact congrArg Fin.val e1

theorem walkJ_val_of_not_mem {N : ℕ} {w : WalkIdx} {e : Link3D M4} (h : e ∉ walkLinks w) :
    ((walkJ N w e : Fin (N + 1 + 1)) : ℕ) = 0 := by
  have e1 : walkJ N w e = (⟨0, by omega⟩ : Fin (N + 1 + 1)) := by
    unfold walkJ
    exact ite_eq_right h
  exact congrArg Fin.val e1

theorem mem_walkLinks_iff_of_walkJ_eq {N : ℕ} {w w' : WalkIdx} (h : walkJ N w = walkJ N w')
    (e : Link3D M4) : e ∈ walkLinks w ↔ e ∈ walkLinks w' := by
  have h1 : ((walkJ N w e : Fin (N + 1 + 1)) : ℕ) = ((walkJ N w' e : Fin (N + 1 + 1)) : ℕ) := by
    rw [h]
  constructor
  · intro a
    by_contra b
    rw [walkJ_val_of_mem a, walkJ_val_of_not_mem b] at h1
    exact one_ne_zero h1
  · intro b
    by_contra a
    rw [walkJ_val_of_not_mem a, walkJ_val_of_mem b] at h1
    exact zero_ne_one h1

/-- **Two walks of the family with the same choice of spins are one walk.** -/
theorem walkJ_injective (N : ℕ) : Function.Injective (walkJ N) := fun _ _ h ↦
  walkLinks_injective fun e ↦ mem_walkLinks_iff_of_walkJ_eq h e

/-- The four links of a square are different. -/
theorem sq_links_ne (p : Plaquette3D M4) :
    ((p.1, p.2.1.1) : Link3D M4) ≠ (shiftSite3D p.1 p.2.1.1, p.2.1.2) ∧
      ((p.1, p.2.1.1) : Link3D M4) ≠ (shiftSite3D p.1 p.2.1.2, p.2.1.1) ∧
      ((p.1, p.2.1.1) : Link3D M4) ≠ (p.1, p.2.1.2) ∧
      ((shiftSite3D p.1 p.2.1.1, p.2.1.2) : Link3D M4) ≠ (shiftSite3D p.1 p.2.1.2, p.2.1.1) ∧
      ((shiftSite3D p.1 p.2.1.1, p.2.1.2) : Link3D M4) ≠ (p.1, p.2.1.2) ∧
      ((shiftSite3D p.1 p.2.1.2, p.2.1.1) : Link3D M4) ≠ (p.1, p.2.1.2) := by
  have hab : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  obtain ⟨h01, -, h03, -, -, -⟩ := square_sites (M := M4) (fun _ ↦ by norm_num) p.1 hab
  exact ⟨fun h ↦ hab (congrArg Prod.snd h), fun h ↦ h03 (congrArg Prod.fst h),
    fun h ↦ hab (congrArg Prod.snd h), fun h ↦ hab (congrArg Prod.snd h).symm,
    fun h ↦ h01 (congrArg Prod.fst h).symm, fun h ↦ hab (congrArg Prod.snd h)⟩

/-- The four links of a line of four steps are different. -/
theorem ln_links_ne (s : Site3D M4) (a : Fin 3) :
    ((s, a) : Link3D M4) ≠ (shiftSite3D s a, a) ∧
      ((s, a) : Link3D M4) ≠ (shiftSite3D (shiftSite3D s a) a, a) ∧
      ((s, a) : Link3D M4) ≠ (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) ∧
      ((shiftSite3D s a, a) : Link3D M4) ≠ (shiftSite3D (shiftSite3D s a) a, a) ∧
      ((shiftSite3D s a, a) : Link3D M4) ≠
        (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) ∧
      ((shiftSite3D (shiftSite3D s a) a, a) : Link3D M4) ≠
        (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := line_sites s a
  exact ⟨fun h ↦ h01 (congrArg Prod.fst h), fun h ↦ h02 (congrArg Prod.fst h),
    fun h ↦ h03 (congrArg Prod.fst h), fun h ↦ h12 (congrArg Prod.fst h),
    fun h ↦ h13 (congrArg Prod.fst h), fun h ↦ h23 (congrArg Prod.fst h)⟩

/-- The choice of a square: one on its four links, zero on every other link. -/
theorem sq_walkJ (N : ℕ) (p : Plaquette3D M4) :
    ((walkJ N (Sum.inl p) (p.1, p.2.1.1) : Fin (N + 1 + 1)) : ℕ) = 1 ∧
      ((walkJ N (Sum.inl p) (shiftSite3D p.1 p.2.1.1, p.2.1.2) : Fin (N + 1 + 1)) : ℕ) = 1 ∧
      ((walkJ N (Sum.inl p) (shiftSite3D p.1 p.2.1.2, p.2.1.1) : Fin (N + 1 + 1)) : ℕ) = 1 ∧
      ((walkJ N (Sum.inl p) (p.1, p.2.1.2) : Fin (N + 1 + 1)) : ℕ) = 1 ∧
      ∀ e : Link3D M4, e ≠ (p.1, p.2.1.1) → e ≠ (shiftSite3D p.1 p.2.1.1, p.2.1.2) →
        e ≠ (shiftSite3D p.1 p.2.1.2, p.2.1.1) → e ≠ (p.1, p.2.1.2) →
        ((walkJ N (Sum.inl p) e : Fin (N + 1 + 1)) : ℕ) = 0 := by
  have hm : ∀ e : Link3D M4, e ∈ walkLinks (Sum.inl p) ↔ e = (p.1, p.2.1.1) ∨
      e = (shiftSite3D p.1 p.2.1.1, p.2.1.2) ∨ e = (shiftSite3D p.1 p.2.1.2, p.2.1.1) ∨
      e = (p.1, p.2.1.2) := fun e ↦ by
    rw [walkLinks_inl]
    exact mem_sqLinks
  refine ⟨walkJ_val_of_mem ((hm _).mpr (Or.inl rfl)),
    walkJ_val_of_mem ((hm _).mpr (Or.inr (Or.inl rfl))),
    walkJ_val_of_mem ((hm _).mpr (Or.inr (Or.inr (Or.inl rfl)))),
    walkJ_val_of_mem ((hm _).mpr (Or.inr (Or.inr (Or.inr rfl)))), fun e q1 q2 q3 q4 ↦ ?_⟩
  refine walkJ_val_of_not_mem fun hmem ↦ ?_
  rcases (hm e).mp hmem with h | h | h | h
  · exact q1 h
  · exact q2 h
  · exact q3 h
  · exact q4 h

/-- The choice of a line: one on its four links, zero on every other link. -/
theorem ln_walkJ (N : ℕ) (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) :
    ((walkJ N (Sum.inr ℓ) (lineSite ℓ.1 ℓ.2.1 ℓ.2.2, ℓ.1) : Fin (N + 1 + 1)) : ℕ) = 1 ∧
      ((walkJ N (Sum.inr ℓ) (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1, ℓ.1) :
        Fin (N + 1 + 1)) : ℕ) = 1 ∧
      ((walkJ N (Sum.inr ℓ)
        (shiftSite3D (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1) ℓ.1, ℓ.1) :
        Fin (N + 1 + 1)) : ℕ) = 1 ∧
      ((walkJ N (Sum.inr ℓ)
        (shiftSite3D (shiftSite3D (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1) ℓ.1) ℓ.1, ℓ.1) :
        Fin (N + 1 + 1)) : ℕ) = 1 ∧
      ∀ e : Link3D M4, e ≠ (lineSite ℓ.1 ℓ.2.1 ℓ.2.2, ℓ.1) →
        e ≠ (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1, ℓ.1) →
        e ≠ (shiftSite3D (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1) ℓ.1, ℓ.1) →
        e ≠ (shiftSite3D (shiftSite3D (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1) ℓ.1) ℓ.1,
          ℓ.1) →
        ((walkJ N (Sum.inr ℓ) e : Fin (N + 1 + 1)) : ℕ) = 0 := by
  have hm : ∀ e : Link3D M4, e ∈ walkLinks (Sum.inr ℓ) ↔ e = (lineSite ℓ.1 ℓ.2.1 ℓ.2.2, ℓ.1) ∨
      e = (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1, ℓ.1) ∨
      e = (shiftSite3D (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1) ℓ.1, ℓ.1) ∨
      e = (shiftSite3D (shiftSite3D (shiftSite3D (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1) ℓ.1) ℓ.1,
        ℓ.1) := fun e ↦ by
    rw [walkLinks_inr]
    exact mem_lnLinks
  refine ⟨walkJ_val_of_mem ((hm _).mpr (Or.inl rfl)),
    walkJ_val_of_mem ((hm _).mpr (Or.inr (Or.inl rfl))),
    walkJ_val_of_mem ((hm _).mpr (Or.inr (Or.inr (Or.inl rfl)))),
    walkJ_val_of_mem ((hm _).mpr (Or.inr (Or.inr (Or.inr rfl)))), fun e q1 q2 q3 q4 ↦ ?_⟩
  refine walkJ_val_of_not_mem fun hmem ↦ ?_
  rcases (hm e).mp hmem with h | h | h | h
  · exact q1 h
  · exact q2 h
  · exact q3 h
  · exact q4 h

/-! ## Section 3. The part of the expansion of one choice of spins -/

/-- The coefficient of a choice that is one on four different links and zero on every other
link: the fourth power of twice the level of the spin one half. -/
theorem prod_cutCoef_of_four (N : ℕ) (κ : ℝ) (J : Link3D M4 → Fin (N + 1 + 1))
    {e₁ e₂ e₃ e₄ : Link3D M4} (n12 : e₁ ≠ e₂) (n13 : e₁ ≠ e₃) (n14 : e₁ ≠ e₄) (n23 : e₂ ≠ e₃)
    (n24 : e₂ ≠ e₄) (n34 : e₃ ≠ e₄) (h1 : ((J e₁ : Fin (N + 1 + 1)) : ℕ) = 1)
    (h2 : ((J e₂ : Fin (N + 1 + 1)) : ℕ) = 1) (h3 : ((J e₃ : Fin (N + 1 + 1)) : ℕ) = 1)
    (h4 : ((J e₄ : Fin (N + 1 + 1)) : ℕ) = 1)
    (h0 : ∀ e : Link3D M4, e ≠ e₁ → e ≠ e₂ → e ≠ e₃ → e ≠ e₄ →
      ((J e : Fin (N + 1 + 1)) : ℕ) = 0) :
    ∏ e : Link3D M4, cutCoef (J e) κ = (2 * spinLevel 1 κ) ^ 4 := by
  have hcc : cutCoef 1 κ = 2 * spinLevel 1 κ := by
    unfold cutCoef
    norm_num
  rw [prod_four_of_support (fun e : Link3D M4 ↦ cutCoef (J e) κ) n12 n13 n14 n23 n24 n34
    (fun e q1 q2 q3 q4 ↦ by simp only [h0 e q1 q2 q3 q4, cutCoef_zero])]
  simp only [h1, h2, h3, h4, hcc]
  ring

/-- The part of the expansion of the cut layer of one choice of spins on the links. -/
def blockOf (κ : ℝ) (N : ℕ) (J : Link3D M4 → Fin (N + 1 + 1))
    (V W : Link3D M4 → SU2Group) : ℝ :=
  ∑ b : (∀ e : Link3D M4, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool,
    cf κ (⟨J, b⟩ : Idx M4 (N + 1)) *
      (ft (⟨J, b⟩ : Idx M4 (N + 1)) V * ft (⟨J, b⟩ : Idx M4 (N + 1)) W)

/-- **The part of one choice of spins** is its coefficient times the mean over the gauge members
of the product over the links of the characters of the spins. -/
theorem blockOf_eq (N : ℕ) (κ : ℝ) (J : Link3D M4 → Fin (N + 1 + 1))
    (V W : Link3D M4 → SU2Group) :
    blockOf κ N J V W = (∏ e : Link3D M4, cutCoef (J e) κ) *
      ∫ τ, ∏ e : Link3D M4, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M4) := by
  unfold blockOf
  rw [integral_prod_spinChar_eq_sum (fun e ↦ ((J e : Fin (N + 1 + 1)) : ℕ)) V W,
    Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_bool, cf_mk, cf_mk, ft_mk_true, ft_mk_true, ft_mk_false, ft_mk_false]
  ring

/-- **The part of the choice of a walk of the family is the term of the walk.** -/
theorem blockOf_walk (N : ℕ) (κ : ℝ) (w : WalkIdx) (V W : Link3D M4 → SU2Group) :
    blockOf κ N (walkJ N w) V W = walkCoef κ w * (walkFam w V * walkFam w W) := by
  rw [blockOf_eq]
  cases w with
  | inl p =>
    obtain ⟨h1, h2, h3, h4, h0⟩ := sq_walkJ N p
    obtain ⟨n12, n13, n14, n23, n24, n34⟩ := sq_links_ne p
    have hs : ∫ τ, ∏ e : Link3D M4, spinChar (walkJ N (Sum.inl p) e) (linkArg τ V W e)
        ∂(siteHaar3D SU2Group M4) = sqChar p V * sqChar p W / 16 :=
      sector_sqChar (fun _ ↦ by norm_num) p
        (fun e ↦ ((walkJ N (Sum.inl p) e : Fin (N + 1 + 1)) : ℕ)) h1 h2 h3 h4 h0 V W
    rw [prod_cutCoef_of_four N κ (walkJ N (Sum.inl p)) n12 n13 n14 n23 n24 n34 h1 h2 h3 h4 h0,
      hs]
    change (2 * spinLevel 1 κ) ^ 4 * (sqChar p V * sqChar p W / 16) =
      spinLevel 1 κ ^ 4 * (sqChar p V * sqChar p W)
    ring
  | inr ℓ =>
    obtain ⟨h1, h2, h3, h4, h0⟩ := ln_walkJ N ℓ
    obtain ⟨n12, n13, n14, n23, n24, n34⟩ := ln_links_ne (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1
    have hs : ∫ τ, ∏ e : Link3D M4, spinChar (walkJ N (Sum.inr ℓ) e) (linkArg τ V W e)
        ∂(siteHaar3D SU2Group M4) = lineChar ℓ V * lineChar ℓ W / 16 :=
      sector_line (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1
        (fun e ↦ ((walkJ N (Sum.inr ℓ) e : Fin (N + 1 + 1)) : ℕ)) h1 h2 h3 h4 h0 V W
    rw [prod_cutCoef_of_four N κ (walkJ N (Sum.inr ℓ)) n12 n13 n14 n23 n24 n34 h1 h2 h3 h4 h0,
      hs]
    change (2 * spinLevel 1 κ) ^ 4 * (lineChar ℓ V * lineChar ℓ W / 16) =
      spinLevel 1 κ ^ 4 * (lineChar ℓ V * lineChar ℓ W)
    ring

/-! ## Section 4. The rest of the expansion and the split -/

open Classical in
/-- The coefficient of an index of the expansion of the cut layer in the rest: zero at the
choices of the closed walks of four links (the range of `walkJ N`), the coefficient of the
expansion at every other. -/
def restCoef (κ : ℝ) (N : ℕ) (i : Idx M4 (N + 1)) : ℝ :=
  if i.1 ∈ Set.range (walkJ N) then 0 else cf κ i

theorem restCoef_of_walk {κ : ℝ} {N : ℕ} {i : Idx M4 (N + 1)}
    (h : i.1 ∈ Set.range (walkJ N)) : restCoef κ N i = 0 := by
  unfold restCoef
  exact ite_eq_left h

theorem restCoef_of_not_walk {κ : ℝ} {N : ℕ} {i : Idx M4 (N + 1)}
    (h : i.1 ∉ Set.range (walkJ N)) : restCoef κ N i = cf κ i := by
  unfold restCoef
  exact ite_eq_right h

/-- The coefficients of the rest are not negative at a coupling that is not negative. -/
theorem restCoef_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (N : ℕ) (i : Idx M4 (N + 1)) :
    0 ≤ restCoef κ N i := by
  by_cases h : i.1 ∈ Set.range (walkJ N)
  · exact (restCoef_of_walk h).ge
  · rw [restCoef_of_not_walk h]
    exact cf_nonneg hκ i

/-- The part of the rest of one choice of spins on the links. -/
def restBlockOf (κ : ℝ) (N : ℕ) (J : Link3D M4 → Fin (N + 1 + 1))
    (V W : Link3D M4 → SU2Group) : ℝ :=
  ∑ b : (∀ e : Link3D M4, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool,
    restCoef κ N (⟨J, b⟩ : Idx M4 (N + 1)) *
      (ft (⟨J, b⟩ : Idx M4 (N + 1)) V * ft (⟨J, b⟩ : Idx M4 (N + 1)) W)

/-- The part of the rest of the choice of a walk is zero. -/
theorem restBlockOf_of_walk (κ : ℝ) {N : ℕ} {J : Link3D M4 → Fin (N + 1 + 1)}
    (V W : Link3D M4 → SU2Group) (hJ : J ∈ Set.range (walkJ N)) :
    restBlockOf κ N J V W = 0 := by
  unfold restBlockOf
  exact Finset.sum_eq_zero fun b _ ↦ by
    rw [restCoef_of_walk (i := (⟨J, b⟩ : Idx M4 (N + 1))) hJ, zero_mul]

/-- The part of the rest of a choice that is not the choice of a walk is its part of the
expansion. -/
theorem restBlockOf_of_not_walk (κ : ℝ) {N : ℕ} {J : Link3D M4 → Fin (N + 1 + 1)}
    (V W : Link3D M4 → SU2Group) (hJ : J ∉ Set.range (walkJ N)) :
    restBlockOf κ N J V W = blockOf κ N J V W := by
  unfold restBlockOf blockOf
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [restCoef_of_not_walk (i := (⟨J, b⟩ : Idx M4 (N + 1))) hJ]

/-- **The split of the cut layer.** The layer of the weight cut at a spin is the sum of the terms
of the 240 closed walks of four links and the sum over all indices with the coefficients of the
rest. -/
theorem cutL_eq_walks_add_rest (N : ℕ) (κ : ℝ) (V W : Link3D M4 → SU2Group) :
    cutL (N + 1) κ V W =
      ∑ w : WalkIdx, walkCoef κ w * (walkFam w V * walkFam w W) +
        ∑ i : Idx M4 (N + 1), restCoef κ N i * (ft i V * ft i W) := by
  have hc : cutL (N + 1) κ V W = ∑ J : Link3D M4 → Fin (N + 1 + 1), blockOf κ N J V W :=
    (cutL_eq_sum (N + 1) κ V W).trans (Fintype.sum_sigma _)
  have hr : ∑ i : Idx M4 (N + 1), restCoef κ N i * (ft i V * ft i W) =
      ∑ J : Link3D M4 → Fin (N + 1 + 1), restBlockOf κ N J V W := Fintype.sum_sigma _
  have hw : ∑ w : WalkIdx, walkCoef κ w * (walkFam w V * walkFam w W) =
      ∑ J : Link3D M4 → Fin (N + 1 + 1), (blockOf κ N J V W - restBlockOf κ N J V W) :=
    Fintype.sum_of_injective (walkJ N) (walkJ_injective N) _ _
      (fun J hJ ↦ by
        change blockOf κ N J V W - restBlockOf κ N J V W = 0
        rw [restBlockOf_of_not_walk κ (N := N) V W hJ, sub_self])
      (fun w ↦ by
        rw [restBlockOf_of_walk κ (N := N) V W (Set.mem_range_self w), sub_zero, blockOf_walk])
  rw [hc, hr, hw, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ ↦ by ring

end

end Aperanton.CutLayerLessTheFourLinkWalks4D
