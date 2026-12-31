/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClayCompleteJaffeWittenTarget4D

/-!
# The rows of the words and of the loop monomials in the target, tied to their own terms

Namespace `Aperanton.RowsTiedToTheirOwnTerms4D`.

## What it binds

The target `ClayCompleteYangMills4D G L` and its statements for one group, for every group, for
every carrier and for the faithful carriers (root 391). The row of a word `w` there is
`Z (M_w + Σ c M_v - constant)`, the sum over a list of pairs `(c, v)`, and the row of a loop
monomial has the same form (`hPin_poly`, `hPin_loopPoly`, `hPin_faithfulLoop`).

## The clause

`OwnTermKept M p mix`: take of every entry of the list a share between 0 and 1, and the whole
of every entry that is a multiple of the own monomial up to a constant; if the shares add up to
`lam` times the own monomial up to a constant, then `lam` is not negative. So the own monomial
stands in its row with a coefficient of at least 1, in whatever way the entries that make it up
are spelled. The clause reads the lattice functions and not the spelling of the entries, since
one function has many spellings: `tr a tr b = tr b tr a`, and for `SU(2)`
`tr A tr B = tr AB + tr AB⁻¹`. `RowsKeepOwnTerm` asks the clause at every monomial and every
level, and for every monomial one bound of the sum of the absolute values of the coefficients at
all levels.

## What it holds

1. `not_ownTermKept_append`, `not_ownTermKept_cons`: a list whose entries of negative total weight
   make up the own monomial, and whose other entries are no multiples of it, is refused; so is the
   list `[(-1, p)]` of a zero row (`not_ownTermKept_zero_row`).
2. `row_eq_own_add_others`: a row that keeps its own term is the own monomial with a coefficient of
   at least 1, plus the entries that are no multiples of it, plus a constant.
   `row_ne_const_add_shares`: it is never the sum of a constant and of shares of its other entries.
   `spelled_sum_nonneg`: where every multiple of the own monomial is spelled like it, the sum of
   the coefficients of the entries spelled like it is not negative.
3. Three criteria for the lists `(-1, p) :: l` with the entry `(1, p)` in `l`:
   `ownTermKept_cons_of_bound` (coefficients of at least 0 and one field at which every monomial
   has its largest value), `ownTermKept_cons_of_degrees` (fields at which every monomial is a power
   of one number, the entries of the power of the own monomial having coefficients of at least 0),
   `ownTermKept_cons_of_independent` (the mean of the own monomial over finitely many moves is not
   in a linear space that holds the constants and the means of the entries that are no images).
4. `RowsTied`, `FaithfulRowsTied` and the statements of the target with them:
   `ClayYangMillsForGroupWithTiedRows4D`, `ClayYangMillsStatementWithTiedRows4D`,
   `ClayYangMillsUniformCarrierStatementWithTiedRows4D`,
   `ClayFaithfulYangMillsStatementWithTiedRows4D`, and that each implies the statement of
   root 391 (`clayYangMillsForGroup_of_tiedRows`, `clayYangMillsStatement_of_tiedRows`,
   `clayYangMillsUniformCarrier_of_tiedRows`, `clayFaithfulYangMillsStatement_of_tiedRows`).
   At every level of a system with tied rows the field of the channel of a word or of a loop
   monomial that is not constant is a positive number times such a row
   (`RowsTied.word_channel`, `RowsTied.loop_channel`, `FaithfulRowsTied.loop_channel`).
5. For `SU(2)`: the constant fields `tetElem θ`, at which every plaquette with two different
   directions has the trace `2 - 32 (sin θ / √3)⁴` (`char_tet_plaq`), so that every word is a power
   of one number there (`word_at_tet`); the product of two loop traces at one site
   (`loopTrace_mul_loopTrace`).
6. THE CONTROLS, for `SU(2)` on every torus: at the word of two plaquettes in the planes 01 and 23
   the list that takes away the same word in the other order and adds one plaquette
   (`swapped_list_refused`), and at the product of the traces of the same two plaquettes the list
   that takes away the two single loops and adds one plaquette (`split_list_refused`): the count
   by the spelling admits both, both rows are the field of the added plaquette, the clause refuses
   both.
-/

set_option autoImplicit false

namespace Aperanton.RowsTiedToTheirOwnTerms4D

noncomputable section

open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)

/-! ## Section 1. The clause -/

section Clause

variable {ι X : Type*}

/-- **A LIST KEEPS THE OWN TERM OF A MONOMIAL.** `M v` is the function of the monomial `v`. Take of
every entry `q = (c, v)` of the list a share `t q` between 0 and 1, and the whole of every entry
whose function is a multiple of the function of `p` up to a constant. If the shares add up to `lam`
times the function of `p` up to a constant, and the function of `p` is not constant, then `lam` is
not negative. -/
def OwnTermKept (M : ι → X → ℝ) (p : ι) (mix : List (ℝ × ι)) : Prop :=
  ∀ t : ℝ × ι → ℝ, (∀ q ∈ mix, 0 ≤ t q ∧ t q ≤ 1) →
    (∀ q ∈ mix, ∀ mu k : ℝ, mu ≠ 0 → (∀ x, M q.2 x = mu * M p x + k) → t q = 1) →
    ∀ lam k : ℝ, (∀ x, (mix.map fun q ↦ t q * (q.1 * M q.2 x)).sum = lam * M p x + k) →
      (∃ x y, M p x ≠ M p y) → 0 ≤ lam

/-- The function of `v` is a multiple of the function of `p`, up to a constant. -/
def IsMultiple (M : ι → X → ℝ) (p v : ι) : Prop :=
  ∃ mu k : ℝ, mu ≠ 0 ∧ ∀ x, M v x = mu * M p x + k

private lemma sum_map_sub_map {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun q ↦ f q - g q).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- At a monomial that is constant there is nothing to keep. -/
theorem ownTermKept_of_constant {M : ι → X → ℝ} {p : ι} (h : ∀ x y, M p x = M p y)
    (mix : List (ℝ × ι)) : OwnTermKept M p mix :=
  fun _ _ _ _ _ _ ⟨x, y, hxy⟩ ↦ absurd (h x y) hxy

/-- The empty list keeps every monomial. -/
theorem ownTermKept_nil (M : ι → X → ℝ) (p : ι) : OwnTermKept M p [] := by
  rintro t - - lam k hsum ⟨x, y, hxy⟩
  have h1 : 0 = lam * M p x + k := hsum x
  have h2 : 0 = lam * M p y + k := hsum y
  have h3 : lam * (M p x - M p y) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact h.ge
  · exact absurd (sub_eq_zero.mp h) hxy

/-! ### What the clause refuses -/

open Classical in
/-- **REFUSED: A LIST THAT TAKES THE OWN MONOMIAL AWAY.** The entries of `l₁` add up to a negative
multiple of the own monomial up to a constant, and the entries of `l₂` are no multiples of it. -/
theorem not_ownTermKept_append {M : ι → X → ℝ} {p : ι} {l₁ l₂ : List (ℝ × ι)} {lam k₀ : ℝ}
    (hlam : lam < 0) (h1 : ∀ x, (l₁.map fun q ↦ q.1 * M q.2 x).sum = lam * M p x + k₀)
    (h12 : ∀ q ∈ l₂, q ∉ l₁) (h2 : ∀ q ∈ l₂, ¬ IsMultiple M p q.2)
    (hne : ∃ x y, M p x ≠ M p y) : ¬ OwnTermKept M p (l₁ ++ l₂) := by
  intro h
  have ht1 : ∀ q ∈ l₁, (if q ∈ l₁ then (1 : ℝ) else 0) = 1 := fun q hq ↦ ite_eq_left hq
  have ht0 : ∀ q ∈ l₂, (if q ∈ l₁ then (1 : ℝ) else 0) = 0 :=
    fun q hq ↦ ite_eq_right (h12 q hq)
  have h01 : ∀ q : ℝ × ι, 0 ≤ (if q ∈ l₁ then (1 : ℝ) else 0) ∧
      (if q ∈ l₁ then (1 : ℝ) else 0) ≤ 1 := by
    intro q
    split_ifs <;> norm_num
  have hm : ∀ q ∈ l₁ ++ l₂, ∀ mu k : ℝ, mu ≠ 0 → (∀ x, M q.2 x = mu * M p x + k) →
      (if q ∈ l₁ then (1 : ℝ) else 0) = 1 := by
    intro q hq mu k hmu hq'
    rcases List.mem_append.mp hq with h' | h'
    · exact ht1 q h'
    · exact absurd ⟨mu, k, hmu, hq'⟩ (h2 q h')
  have hsum : ∀ x, ((l₁ ++ l₂).map fun q ↦
      (if q ∈ l₁ then (1 : ℝ) else 0) * (q.1 * M q.2 x)).sum = lam * M p x + k₀ := by
    intro x
    have e1 : (l₁.map fun q ↦ (if q ∈ l₁ then (1 : ℝ) else 0) * (q.1 * M q.2 x)) =
        l₁.map fun q ↦ q.1 * M q.2 x :=
      List.map_congr_left fun q hq ↦ by rw [ht1 q hq, one_mul]
    have e2 : (l₂.map fun q ↦ (if q ∈ l₁ then (1 : ℝ) else 0) * (q.1 * M q.2 x)).sum = 0 :=
      List.sum_eq_zero fun y hy ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        rw [ht0 q hq, zero_mul]
    rw [List.map_append, List.sum_append, e1, e2, h1 x, add_zero]
  exact absurd (h (fun q ↦ if q ∈ l₁ then 1 else 0) (fun q _ ↦ h01 q) hm lam k₀ hsum hne)
    (not_le.mpr hlam)

/-- **REFUSED: ONE ENTRY AGAINST THE OWN MONOMIAL.** The entry `(c, p')` is a negative multiple of
the own monomial up to a constant, and no other entry is a multiple of it. -/
theorem not_ownTermKept_cons {M : ι → X → ℝ} {p p' : ι} {c mu k₀ : ℝ} {l : List (ℝ × ι)}
    (hc : c * mu < 0) (hp' : ∀ x, M p' x = mu * M p x + k₀)
    (hl : ∀ q ∈ l, ¬ IsMultiple M p q.2) (hne : ∃ x y, M p x ≠ M p y) :
    ¬ OwnTermKept M p ((c, p') :: l) := by
  have hmu : mu ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact lt_irrefl 0 hc
  have h1 : ∀ x, (([(c, p')] : List (ℝ × ι)).map fun q ↦ q.1 * M q.2 x).sum =
      c * mu * M p x + c * k₀ := by
    intro x
    rw [List.map_singleton, List.sum_singleton]
    change c * M p' x = c * mu * M p x + c * k₀
    rw [hp' x]
    ring
  have h12 : ∀ q ∈ l, q ∉ ([(c, p')] : List (ℝ × ι)) := by
    intro q hq hq1
    refine hl q hq ?_
    rw [List.mem_singleton.mp hq1]
    exact ⟨mu, k₀, hmu, hp'⟩
  exact not_ownTermKept_append hc h1 h12 hl hne

/-- **REFUSED: THE ZERO ROW** `M_p - M_p`, at every monomial that is not constant. -/
theorem not_ownTermKept_zero_row {M : ι → X → ℝ} {p : ι} (hne : ∃ x y, M p x ≠ M p y) :
    ¬ OwnTermKept M p [(-1, p)] :=
  not_ownTermKept_cons (mu := 1) (k₀ := 0) (by norm_num) (fun x ↦ by rw [one_mul, add_zero])
    (fun q hq ↦ absurd hq List.not_mem_nil) hne

/-! ### What the clause gives -/

/-- **A ROW THAT KEEPS ITS OWN TERM IS NEVER A CONSTANT PLUS SHARES OF ITS OTHER ENTRIES.** The
shares `s q` are between 0 and 1, and 0 at the entries that are multiples of the own monomial. -/
theorem row_ne_const_add_shares {M : ι → X → ℝ} {p : ι} {mix : List (ℝ × ι)}
    (h : OwnTermKept M p mix) (hne : ∃ x y, M p x ≠ M p y) (s : ℝ × ι → ℝ)
    (hs : ∀ q ∈ mix, 0 ≤ s q ∧ s q ≤ 1) (hs0 : ∀ q ∈ mix, IsMultiple M p q.2 → s q = 0) (k : ℝ) :
    ¬ ∀ x, M p x + (mix.map fun q ↦ q.1 * M q.2 x).sum =
      k + (mix.map fun q ↦ s q * (q.1 * M q.2 x)).sum := by
  intro hrow
  have hsum : ∀ x, (mix.map fun q ↦ (1 - s q) * (q.1 * M q.2 x)).sum = -1 * M p x + k := by
    intro x
    have e1 : (mix.map fun q ↦ (1 - s q) * (q.1 * M q.2 x)) =
        mix.map fun q ↦ q.1 * M q.2 x - s q * (q.1 * M q.2 x) :=
      List.map_congr_left fun q _ ↦ by ring
    rw [e1, sum_map_sub_map]
    linarith [hrow x]
  have h1 := h (fun q ↦ 1 - s q)
    (fun q hq ↦ ⟨sub_nonneg.mpr (hs q hq).2, sub_le_self 1 (hs q hq).1⟩)
    (fun q hq mu k' hmu hq' ↦ by rw [hs0 q hq ⟨mu, k', hmu, hq'⟩, sub_zero]) (-1) k hsum hne
  norm_num at h1

/-- A row that keeps its own term is not constant. -/
theorem row_not_constant {M : ι → X → ℝ} {p : ι} {mix : List (ℝ × ι)}
    (h : OwnTermKept M p mix) (hne : ∃ x y, M p x ≠ M p y) (k : ℝ) :
    ¬ ∀ x, M p x + (mix.map fun q ↦ q.1 * M q.2 x).sum = k := by
  intro hrow
  refine row_ne_const_add_shares h hne (fun _ ↦ 0) (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun _ _ _ ↦ rfl) k fun x ↦ ?_
  have e1 : (mix.map fun q ↦ (0 : ℝ) * (q.1 * M q.2 x)).sum = 0 :=
    List.sum_eq_zero fun y hy ↦ by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
      exact zero_mul _
  rw [hrow x, e1, add_zero]

open Classical in
/-- **THE ROW IN ITS OWN TERM AND THE OTHERS.** A row that keeps its own term is the own monomial
with a coefficient of at least 1, plus the entries that are no multiples of it, plus a constant. -/
theorem row_eq_own_add_others {M : ι → X → ℝ} {p : ι} {mix : List (ℝ × ι)}
    (h : OwnTermKept M p mix) (hne : ∃ x y, M p x ≠ M p y) :
    ∃ a k : ℝ, 1 ≤ a ∧ ∀ x, M p x + (mix.map fun q ↦ q.1 * M q.2 x).sum =
      a * M p x + (mix.map fun q ↦ if IsMultiple M p q.2 then 0 else q.1 * M q.2 x).sum + k := by
  -- the entries that are multiples of the own monomial add up to a multiple of it
  have hmult : ∀ l : List (ℝ × ι), ∃ lam k : ℝ, ∀ x,
      (l.map fun q ↦ (if IsMultiple M p q.2 then (1 : ℝ) else 0) * (q.1 * M q.2 x)).sum =
        lam * M p x + k := by
    intro l
    induction l with
    | nil => exact ⟨0, 0, fun x ↦ by simp⟩
    | cons q l ih =>
        obtain ⟨lam, k, hl⟩ := ih
        by_cases hq : IsMultiple M p q.2
        · obtain ⟨mu, k', -, hq'⟩ := id hq
          refine ⟨q.1 * mu + lam, q.1 * k' + k, fun x ↦ ?_⟩
          rw [List.map_cons, List.sum_cons, hl x, ite_eq_left hq, hq' x]
          ring
        · refine ⟨lam, k, fun x ↦ ?_⟩
          rw [List.map_cons, List.sum_cons, hl x, ite_eq_right hq, zero_mul, zero_add]
  obtain ⟨lam, k, hl⟩ := hmult mix
  have h01 : ∀ q : ℝ × ι, 0 ≤ (if IsMultiple M p q.2 then (1 : ℝ) else 0) ∧
      (if IsMultiple M p q.2 then (1 : ℝ) else 0) ≤ 1 := by
    intro q
    split_ifs <;> norm_num
  have hlam : 0 ≤ lam := h (fun q ↦ if IsMultiple M p q.2 then 1 else 0) (fun q _ ↦ h01 q)
    (fun q _ mu k' hmu hq' ↦ ite_eq_left ⟨mu, k', hmu, hq'⟩) lam k hl hne
  have hpt : ∀ (x : X) (q : ℝ × ι), q.1 * M q.2 x =
      (if IsMultiple M p q.2 then (1 : ℝ) else 0) * (q.1 * M q.2 x) +
        if IsMultiple M p q.2 then 0 else q.1 * M q.2 x := by
    intro x q
    split_ifs
    · rw [one_mul, add_zero]
    · rw [zero_mul, zero_add]
  refine ⟨1 + lam, k, le_add_of_nonneg_right hlam, fun x ↦ ?_⟩
  have hsplit : (mix.map fun q ↦ q.1 * M q.2 x).sum =
      (mix.map fun q ↦ (if IsMultiple M p q.2 then (1 : ℝ) else 0) * (q.1 * M q.2 x)).sum +
        (mix.map fun q ↦ if IsMultiple M p q.2 then 0 else q.1 * M q.2 x).sum := by
    rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun q _ ↦ hpt x q)
  rw [hsplit, hl x]
  ring

open Classical in
/-- **THE COUNT BY THE SPELLING.** Where every multiple of the own monomial in the list is spelled
like it, the sum of the coefficients of the entries spelled like it is not negative. -/
theorem spelled_sum_nonneg {M : ι → X → ℝ} {p : ι} {mix : List (ℝ × ι)}
    (h : OwnTermKept M p mix) (hsp : ∀ q ∈ mix, IsMultiple M p q.2 → q.2 = p)
    (hne : ∃ x y, M p x ≠ M p y) :
    0 ≤ (mix.map fun q ↦ if q.2 = p then q.1 else 0).sum := by
  have h01 : ∀ q : ℝ × ι, 0 ≤ (if q.2 = p then (1 : ℝ) else 0) ∧
      (if q.2 = p then (1 : ℝ) else 0) ≤ 1 := by
    intro q
    split_ifs <;> norm_num
  have hpt : ∀ (x : X) (q : ℝ × ι), (if q.2 = p then (1 : ℝ) else 0) * (q.1 * M q.2 x) =
      (if q.2 = p then q.1 else 0) * M p x := by
    intro x q
    split_ifs with hq
    · rw [hq, one_mul]
    · rw [zero_mul, zero_mul]
  have hsum : ∀ x, (mix.map fun q ↦ (if q.2 = p then (1 : ℝ) else 0) * (q.1 * M q.2 x)).sum =
      (mix.map fun q ↦ if q.2 = p then q.1 else 0).sum * M p x + 0 := by
    intro x
    rw [add_zero, ← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun q _ ↦ hpt x q)
  exact h (fun q ↦ if q.2 = p then 1 else 0) (fun q _ ↦ h01 q)
    (fun q hq mu k hmu hq' ↦ ite_eq_left (hsp q hq ⟨mu, k, hmu, hq'⟩)) _ 0 hsum hne

/-! ### Three criteria for the lists of the towers -/

/-- The sum of the shares, with the first entry `(-1, p)` written out. -/
private lemma shares_cons {M : ι → X → ℝ} {p : ι} {l : List (ℝ × ι)} {t : ℝ × ι → ℝ}
    (htm : ∀ q ∈ (-1, p) :: l, ∀ mu k : ℝ, mu ≠ 0 → (∀ x, M q.2 x = mu * M p x + k) → t q = 1)
    {lam k : ℝ} (hsum : ∀ x, (((-1, p) :: l).map fun q ↦ t q * (q.1 * M q.2 x)).sum =
      lam * M p x + k) (x : X) :
    (l.map fun q ↦ t q * (q.1 * M q.2 x)).sum = (lam + 1) * M p x + k := by
  have h1 : t (-1, p) = 1 :=
    htm (-1, p) List.mem_cons_self 1 0 one_ne_zero fun x ↦ by rw [one_mul, add_zero]
  have hx := hsum x
  rw [List.map_cons, List.sum_cons, h1] at hx
  have hx' : 1 * (-1 * M p x) + (l.map fun q ↦ t q * (q.1 * M q.2 x)).sum = lam * M p x + k := hx
  linarith

/-- **CRITERION: COEFFICIENTS OF AT LEAST 0 AND ONE FIELD OF LARGEST VALUES.** The list
`(-1, p) :: l` keeps the own term if `l` holds the entry `(1, p)`, its coefficients are at least 0,
and every monomial of `l` is largest at the point `b`. -/
theorem ownTermKept_cons_of_bound {M : ι → X → ℝ} {p : ι} {l : List (ℝ × ι)} (b : X)
    (hp : ((1 : ℝ), p) ∈ l) (hc : ∀ q ∈ l, 0 ≤ q.1) (hb : ∀ q ∈ l, ∀ y, M q.2 y ≤ M q.2 b) :
    OwnTermKept M p ((-1, p) :: l) := by
  intro t ht htm lam k hsum hne
  have hbp : ∀ y, M p y ≤ M p b := hb (1, p) hp
  obtain ⟨z, hz⟩ : ∃ z, M p z < M p b := by
    obtain ⟨x, y, hxy⟩ := hne
    rcases lt_or_eq_of_le (hbp x) with h | h
    · exact ⟨x, h⟩
    · exact ⟨y, lt_of_le_of_ne (hbp y) fun h' ↦ hxy (h.trans h'.symm)⟩
  have h2 : t (1, p) = 1 :=
    htm (1, p) (List.mem_cons_of_mem _ hp) 1 0 one_ne_zero fun x ↦ by rw [one_mul, add_zero]
  have e1 := shares_cons htm hsum b
  have e2 := shares_cons htm hsum z
  have hdiff : (l.map fun q ↦ t q * (q.1 * (M q.2 b - M q.2 z))).sum =
      (l.map fun q ↦ t q * (q.1 * M q.2 b)).sum - (l.map fun q ↦ t q * (q.1 * M q.2 z)).sum := by
    rw [← sum_map_sub_map]
    exact congrArg List.sum (List.map_congr_left fun q _ ↦ by ring)
  have hterm : ∀ y ∈ (l.map fun q ↦ t q * (q.1 * (M q.2 b - M q.2 z))), 0 ≤ y := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (ht q (List.mem_cons_of_mem _ hq)).1
      (mul_nonneg (hc q hq) (sub_nonneg.mpr (hb q hq z)))
  have hone : t (1, p) * (1 * (M p b - M p z)) ≤
      (l.map fun q ↦ t q * (q.1 * (M q.2 b - M q.2 z))).sum :=
    List.single_le_sum hterm _ (List.mem_map.mpr ⟨(1, p), hp, rfl⟩)
  rw [h2, one_mul, one_mul] at hone
  by_contra hneg
  have h3 : lam * (M p b - M p z) < 0 :=
    mul_neg_of_neg_of_pos (not_le.mp hneg) (sub_pos.mpr hz)
  have h4 : lam * (M p b - M p z) = (l.map fun q ↦ t q * (q.1 * (M q.2 b - M q.2 z))).sum -
      (M p b - M p z) := by
    rw [hdiff, e1, e2]
    ring
  linarith

private lemma eval_sum_map {α : Type*} (l : List α) (f : α → Polynomial ℝ) (x : ℝ) :
    (l.map f).sum.eval x = (l.map fun q ↦ (f q).eval x).sum := by
  rw [Polynomial.eval_listSum, List.map_map]
  rfl

/-- **CRITERION: POWERS OF ONE NUMBER.** At the points `y i` every monomial `v` of the list has
the value `c v * τ i ^ n v` with `c v > 0`, and `τ` takes infinitely many values. The list
`(-1, p) :: l` keeps the own term if `l` holds the entry `(1, p)`, the own power is not 0, and the
entries of the own power have coefficients of at least 0. The other coefficients are free. -/
theorem ownTermKept_cons_of_degrees {I : Type*} {M : ι → X → ℝ} {p : ι} {l : List (ℝ × ι)}
    {τ : I → ℝ} (hτ : (Set.range τ).Infinite) (y : I → X) (c : ι → ℝ) (n : ι → ℕ)
    (hy : ∀ q ∈ l, ∀ i, M q.2 (y i) = c q.2 * τ i ^ n q.2) (hcpos : ∀ q ∈ l, 0 < c q.2)
    (hp : ((1 : ℝ), p) ∈ l) (hnp : n p ≠ 0) (hc : ∀ q ∈ l, n q.2 = n p → 0 ≤ q.1) :
    OwnTermKept M p ((-1, p) :: l) := by
  intro t ht htm lam k hsum _
  have h2 : t (1, p) = 1 :=
    htm (1, p) (List.mem_cons_of_mem _ hp) 1 0 one_ne_zero fun x ↦ by rw [one_mul, add_zero]
  have hPQ : (l.map fun q ↦ Polynomial.C (t q * q.1 * c q.2) * Polynomial.X ^ n q.2).sum =
      Polynomial.C ((lam + 1) * c p) * Polynomial.X ^ n p + Polynomial.C k := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hτ.mono ?_)
    rintro _ ⟨i, rfl⟩
    change Polynomial.eval (τ i) _ = Polynomial.eval (τ i) _
    have hpi : M p (y i) = c p * τ i ^ n p := hy (1, p) hp i
    have e1 : (l.map fun q ↦
        (Polynomial.C (t q * q.1 * c q.2) * Polynomial.X ^ n q.2).eval (τ i)) =
        l.map fun q ↦ t q * (q.1 * M q.2 (y i)) := by
      refine List.map_congr_left fun q hq ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        hy q hq i]
      ring
    rw [eval_sum_map, e1, shares_cons htm hsum (y i), hpi, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
  have hcoef : (l.map fun q ↦ if n p = n q.2 then t q * q.1 * c q.2 else 0).sum =
      (lam + 1) * c p := by
    have h5 := congrArg (fun r : Polynomial ℝ ↦ r.coeff (n p)) hPQ
    have h6 : (Polynomial.C ((lam + 1) * c p) * Polynomial.X ^ n p + Polynomial.C k).coeff (n p) =
        (lam + 1) * c p := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_of_ne_zero hnp,
        add_zero]
      exact ite_eq_left rfl
    have h7 : ((l.map fun q ↦ Polynomial.C (t q * q.1 * c q.2) * Polynomial.X ^ n q.2).sum).coeff
        (n p) = (l.map fun q ↦ if n p = n q.2 then t q * q.1 * c q.2 else 0).sum := by
      rw [Polynomial.coeff_list_sum_map]
      exact congrArg List.sum (List.map_congr_left fun q _ ↦ Polynomial.coeff_C_mul_X_pow _ _ _)
    exact h7.symm.trans (h5.trans h6)
  have hterm : ∀ z ∈ (l.map fun q ↦ if n p = n q.2 then t q * q.1 * c q.2 else 0), 0 ≤ z := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    split_ifs with hn
    · exact mul_nonneg (mul_nonneg (ht q (List.mem_cons_of_mem _ hq)).1 (hc q hq hn.symm))
        (hcpos q hq).le
    · exact le_rfl
  have hone : (if n p = n p then t (1, p) * 1 * c p else 0) ≤
      (l.map fun q ↦ if n p = n q.2 then t q * q.1 * c q.2 else 0).sum :=
    List.single_le_sum hterm _ (List.mem_map.mpr ⟨(1, p), hp, rfl⟩)
  have hif : (if n p = n p then t (1, p) * 1 * c p else 0) = t (1, p) * 1 * c p := ite_eq_left rfl
  rw [hif, h2, one_mul, one_mul, hcoef] at hone
  have hcp : 0 < c p := hcpos (1, p) hp
  by_contra hneg
  have h3 : lam * c p < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hcp
  linarith

private lemma finsetSum_listSum {Γ α : Type*} [Fintype Γ] (l : List α) (f : α → Γ → ℝ) :
    ∑ h, (l.map fun q ↦ f q h).sum = (l.map fun q ↦ ∑ h, f q h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- **CRITERION: INDEPENDENCE UNDER FINITELY MANY MOVES.** `T h` are finitely many moves of the
points, and `W` is a linear space of functions that holds the constants and does not hold the sum
of the own monomial over the moves. Every entry of `l` has either the same sum over the moves as
the own monomial and a coefficient of at least 0, or a sum over the moves in `W`. Then the list
`(-1, p) :: l`, with the entry `(1, p)` in `l`, keeps the own term. -/
theorem ownTermKept_cons_of_independent {Γ : Type*} [Fintype Γ] {M : ι → X → ℝ} {p : ι}
    {l : List (ℝ × ι)} (T : Γ → X → X) (W : Submodule ℝ (X → ℝ)) (hone : (fun _ ↦ (1 : ℝ)) ∈ W)
    (hpW : (fun x ↦ ∑ h, M p (T h x)) ∉ W) (hp : ((1 : ℝ), p) ∈ l)
    (hl : ∀ q ∈ l, ((∀ x, ∑ h, M q.2 (T h x) = ∑ h, M p (T h x)) ∧ 0 ≤ q.1) ∨
      (fun x ↦ ∑ h, M q.2 (T h x)) ∈ W) :
    OwnTermKept M p ((-1, p) :: l) := by
  intro t ht htm lam k hsum _
  have h2 : t (1, p) = 1 :=
    htm (1, p) (List.mem_cons_of_mem _ hp) 1 0 one_ne_zero fun x ↦ by rw [one_mul, add_zero]
  -- the sum of the shares over the moves is a multiple of the own sum plus an element of `W`
  have hsplit : ∀ l' : List (ℝ × ι), (∀ q ∈ l', q ∈ l) →
      ∃ a : ℝ, ∃ w ∈ W, 0 ≤ a ∧ (((1 : ℝ), p) ∈ l' → 1 ≤ a) ∧
        ∀ x, (l'.map fun q ↦ t q * (q.1 * ∑ h, M q.2 (T h x))).sum =
          a * (∑ h, M p (T h x)) + w x := by
    intro l'
    induction l' with
    | nil =>
        intro _
        exact ⟨0, 0, W.zero_mem, le_rfl, fun h ↦ absurd h List.not_mem_nil, fun x ↦ by simp⟩
    | cons q l' ih =>
        intro hsub
        obtain ⟨a, w, hw, ha, ha1, hx⟩ := ih fun r hr ↦ hsub r (List.mem_cons_of_mem _ hr)
        have hql : q ∈ l := hsub q List.mem_cons_self
        have htq := (ht q (List.mem_cons_of_mem _ hql)).1
        by_cases hq : (∀ x, ∑ h, M q.2 (T h x) = ∑ h, M p (T h x)) ∧ 0 ≤ q.1
        · refine ⟨t q * q.1 + a, w, hw, add_nonneg (mul_nonneg htq hq.2) ha, fun hmem ↦ ?_,
            fun x ↦ ?_⟩
          · rcases List.mem_cons.mp hmem with h' | h'
            · rw [← h', h2, one_mul]
              exact le_add_of_nonneg_right ha
            · exact le_add_of_nonneg_of_le (mul_nonneg htq hq.2) (ha1 h')
          · rw [List.map_cons, List.sum_cons, hx x, hq.1 x]
            ring
        · have hqW := (hl q hql).resolve_left hq
          refine ⟨a, fun x ↦ t q * q.1 * (∑ h, M q.2 (T h x)) + w x,
            W.add_mem (W.smul_mem (t q * q.1) hqW) hw, ha, fun hmem ↦ ?_, fun x ↦ ?_⟩
          · rcases List.mem_cons.mp hmem with h' | h'
            · rw [← h'] at hqW
              exact absurd hqW hpW
            · exact ha1 h'
          · rw [List.map_cons, List.sum_cons, hx x]
            ring
  obtain ⟨a, w, hw, -, ha1, hx⟩ := hsplit l fun _ h ↦ h
  have h1a : 1 ≤ a := ha1 hp
  have hav : ∀ x, a * (∑ h, M p (T h x)) + w x =
      (lam + 1) * (∑ h, M p (T h x)) + (Fintype.card Γ : ℝ) * k := by
    intro x
    have e1 : ∑ h, (l.map fun q ↦ t q * (q.1 * M q.2 (T h x))).sum =
        ∑ h, ((lam + 1) * M p (T h x) + k) :=
      Finset.sum_congr rfl fun h _ ↦ shares_cons htm hsum (T h x)
    rw [finsetSum_listSum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at e1
    rw [← e1, ← hx x]
    refine congrArg List.sum (List.map_congr_left fun q _ ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
  have hzero : lam + 1 - a = 0 := by
    by_contra hd
    refine hpW ?_
    have hfun : (fun x ↦ ∑ h, M p (T h x)) =
        (lam + 1 - a)⁻¹ • (w - ((Fintype.card Γ : ℝ) * k) • fun _ : X ↦ (1 : ℝ)) := by
      funext x
      change ∑ h, M p (T h x) = (lam + 1 - a)⁻¹ * (w x - (Fintype.card Γ : ℝ) * k * 1)
      rw [eq_inv_mul_iff_mul_eq₀ hd]
      linarith [hav x]
    rw [hfun]
    exact W.smul_mem _ (W.sub_mem hw (W.smul_mem _ hone))
  linarith

end Clause

/-! ## Section 2. The clause along the levels -/

section Levels

variable {ι : Type*} {X : ℕ → Type*}

/-- **THE ROWS KEEP THEIR OWN TERMS**: at every monomial and every level the list keeps the own
term, and for every monomial one number bounds the sums of the absolute values of the coefficients
at all levels. -/
structure RowsKeepOwnTerm (M : ∀ m : ℕ, ι → X m → ℝ) (mix : ι → ℕ → List (ℝ × ι)) : Prop where
  /-- The clause at every monomial and every level. -/
  own : ∀ (p : ι) (m : ℕ), OwnTermKept (M m) p (mix p m)
  /-- One bound of the coefficients for all levels. -/
  bounded : ∀ p : ι, ∃ B : ℝ, ∀ m : ℕ, ((mix p m).map fun q ↦ |q.1|).sum ≤ B

/-- The rows along a sequence of levels keep their own terms. -/
theorem RowsKeepOwnTerm.comp {M : ∀ m : ℕ, ι → X m → ℝ} {mix : ι → ℕ → List (ℝ × ι)}
    (h : RowsKeepOwnTerm M mix) (ν : ℕ → ℕ) :
    RowsKeepOwnTerm (X := fun k ↦ X (ν k)) (fun k ↦ M (ν k)) fun p k ↦ mix p (ν k) where
  own p k := h.own p (ν k)
  bounded p := (h.bounded p).imp fun _ hB k ↦ hB (ν k)

/-- **REFUSED: COEFFICIENTS WITHOUT A BOUND** along the levels. -/
theorem not_rowsKeepOwnTerm_of_unbounded {M : ∀ m : ℕ, ι → X m → ℝ} {mix : ι → ℕ → List (ℝ × ι)}
    (p : ι) (hp : ∀ B : ℝ, ∃ m : ℕ, B < ((mix p m).map fun q ↦ |q.1|).sum) :
    ¬ RowsKeepOwnTerm M mix := by
  intro h
  obtain ⟨B, hB⟩ := h.bounded p
  obtain ⟨m, hm⟩ := hp B
  exact absurd (hB m) (not_le.mpr hm)

end Levels

/-! ## Section 3. The words and the loop monomials as functions -/

section Lattice

/-- The word `w` as a function of the site and of the link field. -/
def wordFn {G : Type*} [Group G] (s : G → ℝ) (N : Fin 4 → ℕ) (w : DisplacedPlaqMonomial4D)
    (y : Site4D N × (Link4D N → G)) : ℝ :=
  displacedPlaqMonomial s w y.1 y.2

/-- The loop monomial `p` as a function of the site and of the link field. -/
def loopFn {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (N : Fin 4 → ℕ) (p : ClosedLoopPoly4D) (y : Site4D N × (Link4D N → G)) : ℝ :=
  closedLoopMonomial R p y.1 y.2

/-- **THE ROW OF A WORD THAT KEEPS ITS OWN TERM** is never the sum of a constant and of shares of
its other entries. -/
theorem word_row_ne_const_add_shares {G : Type*} [Group G] {s : G → ℝ} {N : Fin 4 → ℕ}
    {w : DisplacedPlaqMonomial4D} {mix : List (ℝ × DisplacedPlaqMonomial4D)}
    (h : OwnTermKept (wordFn s N) w mix) (hne : ∃ y z, wordFn s N w y ≠ wordFn s N w z)
    (r : ℝ × DisplacedPlaqMonomial4D → ℝ) (hr : ∀ q ∈ mix, 0 ≤ r q ∧ r q ≤ 1)
    (hr0 : ∀ q ∈ mix, IsMultiple (wordFn s N) w q.2 → r q = 0) (k : ℝ) :
    ¬ ∀ (x : Site4D N) (U : Link4D N → G), displacedPlaqCombo s w mix x U =
      k + (mix.map fun q ↦ r q * (q.1 * displacedPlaqMonomial s q.2 x U)).sum :=
  fun hrow ↦ row_ne_const_add_shares h hne r hr hr0 k fun y ↦ hrow y.1 y.2

/-- **THE ROW OF A LOOP MONOMIAL THAT KEEPS ITS OWN TERM** is never the sum of a constant and of
shares of its other entries. -/
theorem loop_row_ne_const_add_shares {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {R : ContUnitaryRep G d} {N : Fin 4 → ℕ} {p : ClosedLoopPoly4D}
    {mix : List (ℝ × ClosedLoopPoly4D)} (h : OwnTermKept (loopFn R N) p mix)
    (hne : ∃ y z, loopFn R N p y ≠ loopFn R N p z)
    (r : ℝ × ClosedLoopPoly4D → ℝ) (hr : ∀ q ∈ mix, 0 ≤ r q ∧ r q ≤ 1)
    (hr0 : ∀ q ∈ mix, IsMultiple (loopFn R N) p q.2 → r q = 0) (k : ℝ) :
    ¬ ∀ (x : Site4D N) (U : Link4D N → G), closedLoopPolyCombo R p mix x U =
      k + (mix.map fun q ↦ r q * (q.1 * closedLoopMonomial R q.2 x U)).sum :=
  fun hrow ↦ row_ne_const_add_shares h hne r hr hr0 k fun y ↦ hrow y.1 y.2

end Lattice

/-! ## Section 4. The target with tied rows -/

section Target

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **THE ROWS OF THE WORDS AND OF THE LOOP MONOMIALS OF A FIELD SYSTEM ARE TIED TO THEIR OWN
TERMS**, on the tori of the levels of the system. -/
structure RowsTied {L : IsCompactConnectedSimpleLieGroup G} {core : GroundedYangMills4DCore G L}
    (S : MultiChannelCurvatureFieldSystem4D G L core) : Prop where
  /-- The rows of the words. -/
  words : RowsKeepOwnTerm (fun m ↦ wordFn L.carrier.wilsonPlaq (cube4 (core.N_lat m))) S.polyMix
  /-- The rows of the loop monomials. -/
  loops : RowsKeepOwnTerm (fun m ↦ loopFn L.carrier.rep (cube4 (core.N_lat m))) S.loopPolyMix

open Classical in
/-- **THE CHANNEL OF A WORD IN A SYSTEM WITH TIED ROWS.** At every level the field of the channel of
a word that is not constant is a positive number times a sum: the own monomial with a coefficient
of at least 1, the entries that are no multiples of it, and a constant. -/
theorem RowsTied.word_channel {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L} {S : MultiChannelCurvatureFieldSystem4D G L core}
    (h : RowsTied S) (w : DisplacedPlaqMonomial4D) (m : ℕ)
    (hne : ∃ y z, wordFn L.carrier.wilsonPlaq (cube4 (core.N_lat m)) w y ≠
      wordFn L.carrier.wilsonPlaq (cube4 (core.N_lat m)) w z) :
    ∃ Z a k : ℝ, 0 < Z ∧ 1 ≤ a ∧
      ∀ y : Site4D (cube4 (core.N_lat m)) × (Link4D (cube4 (core.N_lat m)) → G),
        S.φ_chan (S.embedPoly w) m y.1 y.2 =
          Z * (a * wordFn L.carrier.wilsonPlaq (cube4 (core.N_lat m)) w y +
            ((S.polyMix w m).map fun q ↦
              if IsMultiple (wordFn L.carrier.wilsonPlaq (cube4 (core.N_lat m))) w q.2 then 0
              else q.1 * wordFn L.carrier.wilsonPlaq (cube4 (core.N_lat m)) q.2 y).sum + k) := by
  obtain ⟨a, k, ha, hrow⟩ := row_eq_own_add_others (h.words.own w m) hne
  refine ⟨S.Z_poly w m, a, k - S.c_poly w m, S.hZ_poly_pos w m, ha, fun y ↦ ?_⟩
  have h1 : displacedPlaqCombo L.carrier.wilsonPlaq w (S.polyMix w m) y.1 y.2 = _ := hrow y
  rw [S.hPin_poly w m y.1 y.2, h1]
  ring

open Classical in
/-- **THE CHANNEL OF A LOOP MONOMIAL IN A SYSTEM WITH TIED ROWS**, in the same form. -/
theorem RowsTied.loop_channel {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L} {S : MultiChannelCurvatureFieldSystem4D G L core}
    (h : RowsTied S) (p : ClosedLoopPoly4D) (m : ℕ)
    (hne : ∃ y z, loopFn L.carrier.rep (cube4 (core.N_lat m)) p y ≠
      loopFn L.carrier.rep (cube4 (core.N_lat m)) p z) :
    ∃ Z a k : ℝ, 0 < Z ∧ 1 ≤ a ∧
      ∀ y : Site4D (cube4 (core.N_lat m)) × (Link4D (cube4 (core.N_lat m)) → G),
        S.φ_chan (S.embedLoopPoly p) m y.1 y.2 =
          Z * (a * loopFn L.carrier.rep (cube4 (core.N_lat m)) p y +
            ((S.loopPolyMix p m).map fun q ↦
              if IsMultiple (loopFn L.carrier.rep (cube4 (core.N_lat m))) p q.2 then 0
              else q.1 * loopFn L.carrier.rep (cube4 (core.N_lat m)) q.2 y).sum + k) := by
  obtain ⟨a, k, ha, hrow⟩ := row_eq_own_add_others (h.loops.own p m) hne
  refine ⟨S.Z_loopPoly p m, a, k - S.c_loopPoly p m, S.hZ_loopPoly_pos p m, ha, fun y ↦ ?_⟩
  have h1 : closedLoopPolyCombo L.carrier.rep p (S.loopPolyMix p m) y.1 y.2 = _ := hrow y
  rw [S.hPin_loopPoly p m y.1 y.2, h1]
  ring

/-- **THE TARGET WITH TIED ROWS FOR ONE GROUP AND ONE CARRIER**: a system of the target of root 391
whose rows of words and of loop monomials are tied to their own terms. -/
def ClayYangMillsForGroupWithTiedRows4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ Q : ClayCompleteYangMills4D G L, RowsTied Q.jw1_local_poly

/-- **THE TARGET WITH TIED ROWS FOR EVERY COMPACT CONNECTED SIMPLE LIE GROUP.** -/
def ClayYangMillsStatementWithTiedRows4D : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G],
    Nonempty (IsCompactConnectedSimpleLieGroup G) →
    ∃ L : IsCompactConnectedSimpleLieGroup G, ClayYangMillsForGroupWithTiedRows4D G L

/-- **THE TARGET WITH TIED ROWS FOR EVERY GROUP AND EVERY CARRIER.** -/
def ClayYangMillsUniformCarrierStatementWithTiedRows4D : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G), ClayYangMillsForGroupWithTiedRows4D G L

/-- **THE FAITHFUL FORM**: the rows of the system are tied, and so are the rows of the loop
monomials of the faithful carrier. -/
structure FaithfulRowsTied {d : ℕ} {F : FaithfulGaugeCarrier G d}
    (QF : ClayCompleteFaithfulYangMills4D G F) : Prop where
  /-- The rows of the words and of the loop monomials of the system. -/
  system : RowsTied QF.clay.jw1_local_poly
  /-- The rows of the loop monomials of the faithful carrier. -/
  faithfulLoops :
    RowsKeepOwnTerm (fun m ↦ loopFn F.rep (cube4 (QF.clay.N_lat m))) QF.faithfulLoopMix

open Classical in
/-- **THE CHANNEL OF A LOOP MONOMIAL OF THE FAITHFUL CARRIER**, in the same form. -/
theorem FaithfulRowsTied.loop_channel {d : ℕ} {F : FaithfulGaugeCarrier G d}
    {QF : ClayCompleteFaithfulYangMills4D G F} (h : FaithfulRowsTied QF) (p : ClosedLoopPoly4D)
    (m : ℕ) (hne : ∃ y z, loopFn F.rep (cube4 (QF.clay.N_lat m)) p y ≠
      loopFn F.rep (cube4 (QF.clay.N_lat m)) p z) :
    ∃ Z a k : ℝ, 0 < Z ∧ 1 ≤ a ∧
      ∀ y : Site4D (cube4 (QF.clay.N_lat m)) × (Link4D (cube4 (QF.clay.N_lat m)) → G),
        QF.clay.jw1_local_poly.φ_chan (QF.faithfulLoopChan p) m y.1 y.2 =
          Z * (a * loopFn F.rep (cube4 (QF.clay.N_lat m)) p y +
            ((QF.faithfulLoopMix p m).map fun q ↦
              if IsMultiple (loopFn F.rep (cube4 (QF.clay.N_lat m))) p q.2 then 0
              else q.1 * loopFn F.rep (cube4 (QF.clay.N_lat m)) q.2 y).sum + k) := by
  obtain ⟨a, k, ha, hrow⟩ := row_eq_own_add_others (h.faithfulLoops.own p m) hne
  refine ⟨QF.Z_faithfulLoop p m, a, k - QF.c_faithfulLoop p m, QF.hZ_faithfulLoop_pos p m, ha,
    fun y ↦ ?_⟩
  have h1 : closedLoopPolyCombo F.rep p (QF.faithfulLoopMix p m) y.1 y.2 = _ := hrow y
  rw [QF.hPin_faithfulLoop p m y.1 y.2, h1]
  ring

/-- **THE FAITHFUL TARGET WITH TIED ROWS FOR EVERY COMPACT CONNECTED SIMPLE LIE GROUP.** -/
def ClayFaithfulYangMillsStatementWithTiedRows4D : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G],
    Nonempty (IsCompactConnectedSimpleLieGroup G) →
    ∃ (d : ℕ) (F : FaithfulGaugeCarrier G d) (QF : ClayCompleteFaithfulYangMills4D G F),
      FaithfulRowsTied QF

/-- The tied target for one group and one carrier gives the target of root 391 for them. -/
theorem clayYangMillsForGroup_of_tiedRows {L : IsCompactConnectedSimpleLieGroup G}
    (h : ClayYangMillsForGroupWithTiedRows4D G L) : ClayYangMillsForGroup4D G L :=
  h.elim fun Q _ ↦ ⟨Q⟩

/-- **THE TIED TARGET FOR EVERY GROUP GIVES `ClayYangMillsStatement4D`.** -/
theorem clayYangMillsStatement_of_tiedRows (h : ClayYangMillsStatementWithTiedRows4D) :
    ClayYangMillsStatement4D := by
  intro G _ _ _ _ _ _ _ _ hG
  obtain ⟨L, hL⟩ := h G hG
  exact ⟨L, clayYangMillsForGroup_of_tiedRows hL⟩

/-- The tied target for every carrier gives the statement of root 391 for every carrier. -/
theorem clayYangMillsUniformCarrier_of_tiedRows
    (h : ClayYangMillsUniformCarrierStatementWithTiedRows4D) :
    ClayYangMillsUniformCarrierStatement4D := by
  intro G _ _ _ _ _ _ _ _ L
  exact clayYangMillsForGroup_of_tiedRows (h G L)

/-- The tied target for every carrier gives the tied target for every group. -/
theorem tiedRows_statement_of_uniformCarrier
    (h : ClayYangMillsUniformCarrierStatementWithTiedRows4D) :
    ClayYangMillsStatementWithTiedRows4D := by
  intro G _ _ _ _ _ _ _ _ ⟨L⟩
  exact ⟨L, h G L⟩

/-- The faithful tied target gives the faithful statement of root 391. -/
theorem clayFaithfulYangMillsStatement_of_tiedRows
    (h : ClayFaithfulYangMillsStatementWithTiedRows4D) : ClayFaithfulYangMillsStatement4D := by
  intro G _ _ _ _ _ _ _ _ hG
  obtain ⟨d, F, QF, -⟩ := h G hG
  exact ⟨d, F, ⟨QF⟩⟩

/-- The faithful tied target gives the tied target. -/
theorem tiedRows_statement_of_faithful (h : ClayFaithfulYangMillsStatementWithTiedRows4D) :
    ClayYangMillsStatementWithTiedRows4D := by
  intro G _ _ _ _ _ _ _ _ hG
  obtain ⟨_, _, QF, hQF⟩ := h G hG
  exact ⟨QF.L, QF.clay, hQF.system⟩

/-- **A FAITHFUL CARRIER.** The faithful system made from a system with tied rows has tied rows:
its lists are the lists of the system. -/
theorem faithfulRowsTied_of_rowsTied (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) (Q : ClayCompleteYangMills4D G L)
    (h : RowsTied Q.jw1_local_poly) : FaithfulRowsTied (clayComplete_to_faithful L hfaith Q) where
  system := h
  faithfulLoops := h.loops

end Target

/-! ## Section 5. Constant fields of `SU(2)` at which every word is a power of one number -/

section Tetrahedron

local notation "χ" => charPlaq SU2Group su2FundRep

/-- The character of the unit element is 2. -/
theorem char_one : χ 1 = 2 := by
  change ((su2FundRep.ρ 1).trace).re = 2
  rw [su2FundRep.ρ_one, Matrix.trace_one]
  simp

private lemma char_pair (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    χ (su2OfPair a b h) = 2 * a.re := by
  change ((!![a, -star b; b, star a] : Matrix (Fin 2) (Fin 2) ℂ).trace).re = 2 * a.re
  rw [Matrix.trace_fin_two_of, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

private lemma char_mul_pair (a b c d : ℂ) (h : Complex.normSq a + Complex.normSq b = 1)
    (h' : Complex.normSq c + Complex.normSq d = 1) :
    χ (su2OfPair a b h * su2OfPair c d h') =
      2 * (a.re * c.re - a.im * c.im - (b.re * d.re + b.im * d.im)) := by
  change ((!![a, -star b; b, star a] * !![c, -star d; d, star c] :
    Matrix (Fin 2) (Fin 2) ℂ).trace).re = _
  rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **THE PRODUCT OF TWO TRACES OF `SU(2)`**: `tr A tr B = tr AB + tr AB⁻¹`. -/
theorem char_mul_char (A B : SU2Group) : χ A * χ B = χ (A * B) + χ (A * B⁻¹) := by
  obtain ⟨a, b, h, rfl⟩ : ∃ a b h, A = su2OfPair a b h := ⟨_, _, _, su2_eq_su2OfPair A⟩
  obtain ⟨c, d, h', rfl⟩ : ∃ c d h', B = su2OfPair c d h' := ⟨_, _, _, su2_eq_su2OfPair B⟩
  rw [su2OfPair_inv, char_mul_pair, char_mul_pair, char_pair, char_pair, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

/-- **THE TRACE OF A COMMUTATOR** of two elements of `SU(2)` given by their first columns: 2 less
four times the square of the length of the cross product of their vector parts. -/
theorem char_commutator (a b c d : ℂ) (h : Complex.normSq a + Complex.normSq b = 1)
    (h' : Complex.normSq c + Complex.normSq d = 1) :
    χ (su2OfPair a b h * su2OfPair c d h' * (su2OfPair a b h)⁻¹ * (su2OfPair c d h')⁻¹) =
      2 - 4 * ((b.re * d.im - b.im * d.re) ^ 2 + (b.im * c.im - a.im * d.im) ^ 2 +
        (a.im * d.re - b.re * c.im) ^ 2) := by
  have ha : a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im) = 1 := by
    rw [← Complex.normSq_apply, ← Complex.normSq_apply]
    exact h
  have hc : c.re * c.re + c.im * c.im + (d.re * d.re + d.im * d.im) = 1 := by
    rw [← Complex.normSq_apply, ← Complex.normSq_apply]
    exact h'
  rw [su2OfPair_inv, su2OfPair_inv]
  change ((!![a, -star b; b, star a] * !![c, -star d; d, star c] *
    !![star a, -star (-b); -b, star (star a)] * !![star c, -star (-d); -d, star (star c)] :
    Matrix (Fin 2) (Fin 2) ℂ).trace).re = _
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  linear_combination
    (2 * (c.re * c.re + c.im * c.im + (d.re * d.re + d.im * d.im))) * ha + 2 * hc

/-- The first coordinates of the four corners of a tetrahedron. -/
def tetA : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- The second coordinates of the four corners of a tetrahedron. -/
def tetB : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- The third coordinates of the four corners of a tetrahedron. -/
def tetC : Fin 4 → ℝ := ![1, -1, -1, 1]

private lemma tet_norm (μ : Fin 4) :
    tetA μ * tetA μ + (tetB μ * tetB μ + tetC μ * tetC μ) = 3 := by
  fin_cases μ <;> norm_num [tetA, tetB, tetC]

private lemma tet_cross {μ ν : Fin 4} (h : μ ≠ ν) :
    (tetB μ * tetC ν - tetC μ * tetB ν) ^ 2 + (tetC μ * tetA ν - tetA μ * tetC ν) ^ 2 +
      (tetA μ * tetB ν - tetB μ * tetA ν) ^ 2 = 8 := by
  fin_cases μ <;> fin_cases ν <;>
    first
    | exact absurd rfl h
    | norm_num [tetA, tetB, tetC]

private lemma tet_unit (θ : ℝ) (μ : Fin 4) :
    Complex.normSq ⟨Real.cos θ, tetA μ * (Real.sin θ / Real.sqrt 3)⟩ +
      Complex.normSq ⟨tetB μ * (Real.sin θ / Real.sqrt 3),
        tetC μ * (Real.sin θ / Real.sqrt 3)⟩ = 1 := by
  have h3 : Real.sin θ / Real.sqrt 3 * (Real.sin θ / Real.sqrt 3) * 3 = Real.sin θ ^ 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [Complex.normSq_mk, Complex.normSq_mk]
  linear_combination Real.sin θ / Real.sqrt 3 * (Real.sin θ / Real.sqrt 3) * tet_norm μ + h3 +
    Real.sin_sq_add_cos_sq θ

/-- The four elements of `SU(2)` at the angle `θ`, one for each direction. -/
def tetElem (θ : ℝ) (μ : Fin 4) : SU2Group :=
  su2OfPair ⟨Real.cos θ, tetA μ * (Real.sin θ / Real.sqrt 3)⟩
    ⟨tetB μ * (Real.sin θ / Real.sqrt 3), tetC μ * (Real.sin θ / Real.sqrt 3)⟩ (tet_unit θ μ)

/-- The trace of every plaquette of the constant field of the angle `θ`. -/
def tetTrace (θ : ℝ) : ℝ := 2 - 32 * (Real.sin θ / Real.sqrt 3) ^ 4

/-- **EVERY PLAQUETTE WITH TWO DIFFERENT DIRECTIONS HAS THE SAME TRACE** at the constant field of
the angle `θ`. -/
theorem char_tet_plaq (θ : ℝ) {μ ν : Fin 4} (h : μ ≠ ν) :
    χ (tetElem θ μ * tetElem θ ν * (tetElem θ μ)⁻¹ * (tetElem θ ν)⁻¹) = tetTrace θ := by
  unfold tetElem tetTrace
  rw [char_commutator]
  dsimp only
  linear_combination (-4 * (Real.sin θ / Real.sqrt 3) ^ 4) * tet_cross h

/-- The trace of the plaquettes takes infinitely many values. -/
theorem tetTrace_range_infinite : (Set.range tetTrace).Infinite := by
  have h0 : tetTrace 0 = 2 := by simp [tetTrace]
  have h1 : tetTrace (Real.pi / 2) < tetTrace 0 := by
    rw [h0, tetTrace, Real.sin_pi_div_two]
    have h2 : 0 < (1 / Real.sqrt 3) ^ 4 := by positivity
    linarith
  have hc : Continuous tetTrace :=
    continuous_const.sub (continuous_const.mul ((Real.continuous_sin.div_const _).pow 4))
  exact (Set.Icc_infinite h1).mono
    ((intermediate_value_Icc' Real.pi_div_two_pos.le hc.continuousOn).trans
      (Set.image_subset_range _ _))

/-- The number of the plaquettes of a word that have two different directions. -/
def properCount (w : DisplacedPlaqMonomial4D) : ℕ :=
  (w.map fun it ↦ if it.2.1 = it.2.2 then 0 else 1).sum

/-- The value of the plaquettes of a word that have one direction only. -/
def flatFactor (w : DisplacedPlaqMonomial4D) : ℝ :=
  (w.map fun it ↦ if it.2.1 = it.2.2 then (2 : ℝ) else 1).prod

/-- The value of the plaquettes with one direction only is positive. -/
theorem flatFactor_pos (w : DisplacedPlaqMonomial4D) : 0 < flatFactor w := by
  unfold flatFactor
  induction w with
  | nil => simp
  | cons it w ih =>
      rw [List.map_cons, List.prod_cons]
      refine mul_pos ?_ ih
      split_ifs <;> norm_num

/-- **EVERY WORD IS A POWER OF ONE NUMBER** at the constant fields: the trace of the plaquettes to
the number of its plaquettes with two different directions, times a positive constant. -/
theorem word_at_tet {N : Fin 4 → ℕ} (w : DisplacedPlaqMonomial4D) (x : Site4D N) (θ : ℝ) :
    displacedPlaqMonomial χ w x (fun e : Link4D N ↦ tetElem θ e.2) =
      flatFactor w * tetTrace θ ^ properCount w := by
  unfold displacedPlaqMonomial flatFactor properCount
  induction w with
  | nil => simp
  | cons it w ih =>
      have h1 : χ (orientedPlaqHolonomy4D (fun e : Link4D N ↦ tetElem θ e.2)
          (x + idxSite N it.1) it.2.1 it.2.2) =
          (if it.2.1 = it.2.2 then (2 : ℝ) else 1) *
            tetTrace θ ^ (if it.2.1 = it.2.2 then 0 else 1) := by
        change χ (tetElem θ it.2.1 * tetElem θ it.2.2 * (tetElem θ it.2.1)⁻¹ *
          (tetElem θ it.2.2)⁻¹) = _
        split_ifs with h
        · rw [h, mul_inv_cancel_right, mul_inv_cancel, char_one, pow_zero, mul_one]
        · rw [char_tet_plaq θ h, pow_one, one_mul]
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [ih, h1, pow_add]
      ring

/-- Two powers of one number that takes infinitely many values, of different orders, are no
multiples of each other up to a constant. -/
theorem not_multiple_of_orders {I : Type*} {τ : I → ℝ} (hτ : (Set.range τ).Infinite)
    {c c' mu k : ℝ} {n n' : ℕ} (hc : c ≠ 0) (hn : n ≠ 0) (hnn : n ≠ n') :
    ¬ ∀ i, c * τ i ^ n = mu * (c' * τ i ^ n') + k := by
  intro h
  have hPQ : Polynomial.C c * Polynomial.X ^ n =
      Polynomial.C (mu * c') * Polynomial.X ^ n' + Polynomial.C k := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hτ.mono ?_)
    rintro _ ⟨i, rfl⟩
    change Polynomial.eval (τ i) _ = Polynomial.eval (τ i) _
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_pow,
      Polynomial.eval_X, h i]
    ring
  have h5 := congrArg (fun r : Polynomial ℝ ↦ r.coeff n) hPQ
  have h6 : (Polynomial.C c * Polynomial.X ^ n).coeff n = c :=
    (Polynomial.coeff_C_mul_X_pow c n n).trans (ite_eq_left rfl)
  have h7 : (Polynomial.C (mu * c') * Polynomial.X ^ n' + Polynomial.C k).coeff n = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_of_ne_zero hn,
      add_zero]
    exact ite_eq_right hnn
  exact hc (h6.symm.trans (h5.trans h7))

/-- A word with a plaquette in two different directions is not constant, for `SU(2)`, on every
torus. -/
theorem wordFn_not_constant (N : Fin 4 → ℕ) {w : DisplacedPlaqMonomial4D}
    (hw : properCount w ≠ 0) : ∃ y z, wordFn χ N w y ≠ wordFn χ N w z := by
  by_contra hcon
  push Not at hcon
  refine not_multiple_of_orders (c' := 0) (mu := 0) (n' := 0)
    (k := wordFn χ N w (0, fun e ↦ tetElem 0 e.2)) tetTrace_range_infinite
    (flatFactor_pos w).ne' hw hw fun θ ↦ ?_
  rw [zero_mul, zero_add, ← word_at_tet w (0 : Site4D N) θ]
  exact hcon (0, fun e ↦ tetElem θ e.2) (0, fun e ↦ tetElem 0 e.2)

/-- A word is no multiple of a word with another number of plaquettes in two different
directions, for `SU(2)`, on every torus. -/
theorem word_not_multiple (N : Fin 4 → ℕ) {w v : DisplacedPlaqMonomial4D}
    (hv : properCount v ≠ 0) (hvw : properCount v ≠ properCount w) :
    ¬ IsMultiple (wordFn χ N) w v := by
  rintro ⟨mu, k, -, h⟩
  refine not_multiple_of_orders (c' := flatFactor w) (mu := mu) (k := k)
    tetTrace_range_infinite (flatFactor_pos v).ne' hv hvw fun θ ↦ ?_
  rw [← word_at_tet v (0 : Site4D N) θ, ← word_at_tet w (0 : Site4D N) θ]
  exact h (0, fun e ↦ tetElem θ e.2)

end Tetrahedron

/-! ## Section 6. Two traces of loops at one site -/

section Loops

/-- The loop run backwards. -/
def backSteps (s : List (Fin 4 × Bool)) : List (Fin 4 × Bool) :=
  (s.map fun st ↦ (st.1, !st.2)).reverse

private lemma walkEnd_append {N : Fin 4 → ℕ} (y : Site4D N) (s₁ s₂ : List (Fin 4 × Bool)) :
    walkEndSite4D y (s₁ ++ s₂) = walkEndSite4D (walkEndSite4D y s₁) s₂ := by
  induction s₁ generalizing y with
  | nil => rfl
  | cons st rest ih => exact ih (stepSite4D y st)

private lemma holonomy_append {N : Fin 4 → ℕ} {G : Type*} [Group G] (U : Link4D N → G)
    (y : Site4D N) (s₁ s₂ : List (Fin 4 × Bool)) :
    pathHolonomy4D U y (s₁ ++ s₂) =
      pathHolonomy4D U y s₁ * pathHolonomy4D U (walkEndSite4D y s₁) s₂ := by
  induction s₁ generalizing y with
  | nil => simp [pathHolonomy4D, walkEndSite4D]
  | cons st rest ih =>
      simp only [List.cons_append, pathHolonomy4D, walkEndSite4D]
      rw [ih (stepSite4D y st), mul_assoc]

private lemma netLoopDisp_append (s₁ s₂ : List (Fin 4 × Bool)) :
    netLoopDisp4D (s₁ ++ s₂) = netLoopDisp4D s₁ + netLoopDisp4D s₂ := by
  induction s₁ with
  | nil => simp [netLoopDisp4D]
  | cons st rest ih => simp only [List.cons_append, netLoopDisp4D, ih, add_assoc]

private lemma backSteps_cons (st : Fin 4 × Bool) (rest : List (Fin 4 × Bool)) :
    backSteps (st :: rest) = backSteps rest ++ [(st.1, !st.2)] := by
  unfold backSteps
  rw [List.map_cons, List.reverse_cons]

private lemma netLoopDisp_backSteps (s : List (Fin 4 × Bool)) :
    netLoopDisp4D (backSteps s) = -netLoopDisp4D s := by
  induction s with
  | nil => simp [backSteps, netLoopDisp4D]
  | cons st rest ih =>
      rw [backSteps_cons, netLoopDisp_append, ih]
      rcases st with ⟨μ, _ | _⟩ <;> simp [netLoopDisp4D]

private lemma step_back {N : Fin 4 → ℕ} (y : Site4D N) (st : Fin 4 × Bool) :
    stepSite4D (stepSite4D y st) (st.1, !st.2) = y := by
  rcases st with ⟨μ, _ | _⟩ <;> simp [stepSite4D]

private lemma walkEnd_backSteps {N : Fin 4 → ℕ} (y : Site4D N) (s : List (Fin 4 × Bool)) :
    walkEndSite4D (walkEndSite4D y s) (backSteps s) = y := by
  induction s generalizing y with
  | nil => rfl
  | cons st rest ih =>
      rw [backSteps_cons, walkEnd_append]
      change walkEndSite4D (walkEndSite4D (walkEndSite4D (stepSite4D y st) rest)
        (backSteps rest)) [(st.1, !st.2)] = y
      rw [ih (stepSite4D y st)]
      exact step_back y st

private lemma holonomy_backSteps {N : Fin 4 → ℕ} {G : Type*} [Group G] (U : Link4D N → G)
    (y : Site4D N) (s : List (Fin 4 × Bool)) :
    pathHolonomy4D U (walkEndSite4D y s) (backSteps s) = (pathHolonomy4D U y s)⁻¹ := by
  induction s generalizing y with
  | nil => simp [backSteps, pathHolonomy4D]
  | cons st rest ih =>
      have h1 : pathHolonomy4D U (stepSite4D y st) [(st.1, !st.2)] =
          (stepLinkElem4D U y st)⁻¹ := by
        rcases st with ⟨μ, _ | _⟩ <;> simp [pathHolonomy4D, stepLinkElem4D, stepSite4D]
      rw [backSteps_cons, holonomy_append]
      change pathHolonomy4D U (walkEndSite4D (stepSite4D y st) rest) (backSteps rest) *
        pathHolonomy4D U (walkEndSite4D (walkEndSite4D (stepSite4D y st) rest) (backSteps rest))
          [(st.1, !st.2)] = (stepLinkElem4D U y st * pathHolonomy4D U (stepSite4D y st) rest)⁻¹
      rw [ih (stepSite4D y st), walkEnd_backSteps, h1, mul_inv_rev]

local notation "χ" => charPlaq SU2Group su2FundRep

/-- The trace of a closed loop is the character of its holonomy. -/
theorem loopTrace_eq {N : Fin 4 → ℕ} (δ : Fin 4 → ℤ) {A : List (Fin 4 × Bool)}
    (hA : netLoopDisp4D A = 0) (x : Site4D N) (U : Link4D N → SU2Group) :
    closedLoopTraceObs su2FundRep δ A false x U = χ (pathHolonomy4D U (x + idxSite N δ) A) := by
  unfold closedLoopTraceObs
  rw [ite_eq_left hA]
  rfl

private lemma walkEnd_closed {N : Fin 4 → ℕ} (y : Site4D N) {A : List (Fin 4 × Bool)}
    (hA : netLoopDisp4D A = 0) : walkEndSite4D y A = y := by
  rw [walkEndSite4D_eq_add_disp, hA]
  funext μ
  simp [idxSite]

/-- **THE PRODUCT OF TWO LOOP TRACES OF `SU(2)` AT ONE SITE** is the sum of two loop traces: of the
one loop after the other, and of the one after the other run backwards. -/
theorem loopTrace_mul_loopTrace {N : Fin 4 → ℕ} (δ : Fin 4 → ℤ) {A B : List (Fin 4 × Bool)}
    (hA : netLoopDisp4D A = 0) (hB : netLoopDisp4D B = 0) (x : Site4D N)
    (U : Link4D N → SU2Group) :
    closedLoopMonomial su2FundRep [(δ, A, false), (δ, B, false)] x U =
      closedLoopMonomial su2FundRep [(δ, A ++ B, false)] x U +
        closedLoopMonomial su2FundRep [(δ, A ++ backSteps B, false)] x U := by
  have hAB : netLoopDisp4D (A ++ B) = 0 := by rw [netLoopDisp_append, hA, hB, add_zero]
  have hAB' : netLoopDisp4D (A ++ backSteps B) = 0 := by
    rw [netLoopDisp_append, netLoopDisp_backSteps, hA, hB, neg_zero, add_zero]
  have h1 : pathHolonomy4D U (x + idxSite N δ) (backSteps B) =
      (pathHolonomy4D U (x + idxSite N δ) B)⁻¹ := by
    have h2 := holonomy_backSteps U (x + idxSite N δ) B
    rwa [walkEnd_closed _ hB] at h2
  unfold closedLoopMonomial
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [loopTrace_eq δ hA, loopTrace_eq δ hB, loopTrace_eq δ hAB, loopTrace_eq δ hAB',
    holonomy_append, holonomy_append, walkEnd_closed _ hA, h1]
  exact char_mul_char _ _

end Loops

/-! ## Section 7. The controls: two lists that the count by the spelling admits -/

section Controls

local notation "χ" => charPlaq SU2Group su2FundRep

/-- The plaquette in the plane of the axes `μ` and `ν` at the site, as a letter of a word. -/
def plaqLetter (μ ν : Fin 4) : (Fin 4 → ℤ) × Fin 4 × Fin 4 := (0, μ, ν)

/-- The steps round the plaquette in the plane of the axes `μ` and `ν`. -/
def plaqWalk (μ ν : Fin 4) : List (Fin 4 × Bool) := [(μ, true), (ν, true), (μ, false), (ν, false)]

/-- The list at the word of two plaquettes that takes away the same word in the other order and
adds the first plaquette. -/
def swappedList : List (ℝ × DisplacedPlaqMonomial4D) :=
  [(-1, [plaqLetter 2 3, plaqLetter 0 1]), (1, [plaqLetter 0 1])]

/-- **CONTROL: THE SAME WORD IN THE OTHER ORDER.** At the word of the plaquettes in the planes 01
and 23, for `SU(2)` on every torus, `swappedList` holds no entry spelled like the word, so that the
count by the spelling is 0 and admits it; its row is the first plaquette; the clause refuses it. -/
theorem swapped_list_refused (N : Fin 4 → ℕ) :
    (∀ q ∈ swappedList, q.2 ≠ [plaqLetter 0 1, plaqLetter 2 3]) ∧
    (∀ (x : Site4D N) (U : Link4D N → SU2Group),
      displacedPlaqCombo χ [plaqLetter 0 1, plaqLetter 2 3] swappedList x U =
        displacedPlaqMonomial χ [plaqLetter 0 1] x U) ∧
    ¬ OwnTermKept (wordFn χ N) [plaqLetter 0 1, plaqLetter 2 3] swappedList := by
  have hcount2 : properCount [plaqLetter 0 1, plaqLetter 2 3] = 2 := by
    simp [properCount, plaqLetter]
  have hcount1 : properCount [plaqLetter 0 1] = 1 := by
    simp [properCount, plaqLetter]
  have hswap : ∀ (x : Site4D N) (U : Link4D N → SU2Group),
      displacedPlaqMonomial χ [plaqLetter 2 3, plaqLetter 0 1] x U =
        displacedPlaqMonomial χ [plaqLetter 0 1, plaqLetter 2 3] x U := by
    intro x U
    unfold displacedPlaqMonomial
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact mul_comm _ _
  refine ⟨?_, fun x U ↦ ?_, ?_⟩
  · intro q hq
    unfold swappedList at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [plaqLetter]
    · rw [List.mem_singleton.mp hq]
      simp
  · change displacedPlaqMonomial χ [plaqLetter 0 1, plaqLetter 2 3] x U +
      (-1 * displacedPlaqMonomial χ [plaqLetter 2 3, plaqLetter 0 1] x U +
        (1 * displacedPlaqMonomial χ [plaqLetter 0 1] x U + 0)) = _
    rw [hswap x U]
    ring
  · refine not_ownTermKept_cons (mu := 1) (k₀ := 0) (by norm_num) (fun y ↦ ?_) (fun q hq ↦ ?_)
      (wordFn_not_constant N (by rw [hcount2]; norm_num))
    · rw [one_mul, add_zero]
      exact hswap y.1 y.2
    · rw [List.mem_singleton.mp hq]
      exact word_not_multiple N (by rw [hcount1]; norm_num) (by rw [hcount1, hcount2]; norm_num)

/-- The value of a loop monomial of plaquettes at the constant fields. -/
private lemma loop_at_tet {N : Fin 4 → ℕ} {μ ν : Fin 4} (h : μ ≠ ν) (x : Site4D N) (θ : ℝ) :
    closedLoopTraceObs su2FundRep 0 (plaqWalk μ ν) false x
      (fun e : Link4D N ↦ tetElem θ e.2) = tetTrace θ := by
  have h0 : netLoopDisp4D (plaqWalk μ ν) = 0 := by
    funext α
    simp only [plaqWalk, netLoopDisp4D, ↓reduceIte, Bool.false_eq_true, Pi.add_apply,
      Pi.neg_apply, Pi.zero_apply]
    ring
  rw [loopTrace_eq 0 h0, ← char_tet_plaq θ h]
  refine congrArg (charPlaq SU2Group su2FundRep) ?_
  change tetElem θ μ * (tetElem θ ν * ((tetElem θ μ)⁻¹ * ((tetElem θ ν)⁻¹ * 1))) = _
  group

/-- The product of the traces of the plaquettes in the planes 01 and 23. -/
def twoTraces : ClosedLoopPoly4D := [(0, plaqWalk 0 1, false), (0, plaqWalk 2 3, false)]

/-- The list at the product of two loop traces that takes away the two single loops that make it up
and adds the first plaquette. -/
def splitList : List (ℝ × ClosedLoopPoly4D) :=
  [(-1, [(0, plaqWalk 0 1 ++ plaqWalk 2 3, false)]),
    (-1, [(0, plaqWalk 0 1 ++ backSteps (plaqWalk 2 3), false)]),
    (1, [(0, plaqWalk 0 1, false)])]

/-- **CONTROL: THE TWO LOOPS OF A PRODUCT OF TWO TRACES.** At the product of the traces of the
plaquettes in the planes 01 and 23, for `SU(2)` on every torus, `splitList` holds no entry spelled
like the product, so that the count by the spelling is 0 and admits it; its row is the first
plaquette; the clause refuses it. -/
theorem split_list_refused (N : Fin 4 → ℕ) :
    (∀ q ∈ splitList, q.2 ≠ twoTraces) ∧
    (∀ (x : Site4D N) (U : Link4D N → SU2Group),
      closedLoopPolyCombo su2FundRep twoTraces splitList x U =
        closedLoopMonomial su2FundRep [(0, plaqWalk 0 1, false)] x U) ∧
    ¬ OwnTermKept (loopFn su2FundRep N) twoTraces splitList := by
  have hcl : ∀ μ ν : Fin 4, netLoopDisp4D (plaqWalk μ ν) = 0 := by
    intro μ ν
    funext α
    simp only [plaqWalk, netLoopDisp4D, ↓reduceIte, Bool.false_eq_true, Pi.add_apply,
      Pi.neg_apply, Pi.zero_apply]
    ring
  have hsplit : ∀ (x : Site4D N) (U : Link4D N → SU2Group),
      closedLoopMonomial su2FundRep twoTraces x U =
        closedLoopMonomial su2FundRep [(0, plaqWalk 0 1 ++ plaqWalk 2 3, false)] x U +
          closedLoopMonomial su2FundRep [(0, plaqWalk 0 1 ++ backSteps (plaqWalk 2 3), false)]
            x U := loopTrace_mul_loopTrace 0 (hcl 0 1) (hcl 2 3)
  have hone : ∀ (x : Site4D N) (θ : ℝ),
      closedLoopMonomial su2FundRep [(0, plaqWalk 0 1, false)] x
        (fun e : Link4D N ↦ tetElem θ e.2) = 1 * tetTrace θ ^ 1 := by
    intro x θ
    unfold closedLoopMonomial
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [loop_at_tet (μ := 0) (ν := 1) (by decide) x θ, one_mul, pow_one]
  have htwo : ∀ (x : Site4D N) (θ : ℝ),
      closedLoopMonomial su2FundRep twoTraces x (fun e : Link4D N ↦ tetElem θ e.2) =
        1 * tetTrace θ ^ 2 := by
    intro x θ
    unfold closedLoopMonomial twoTraces
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [loop_at_tet (μ := 0) (ν := 1) (by decide) x θ,
      loop_at_tet (μ := 2) (ν := 3) (by decide) x θ, one_mul, sq]
  refine ⟨?_, fun x U ↦ ?_, ?_⟩
  · intro q hq h
    have hlen := congrArg List.length h
    unfold splitList at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [twoTraces] at hlen
  · change closedLoopMonomial su2FundRep twoTraces x U +
      (-1 * closedLoopMonomial su2FundRep [(0, plaqWalk 0 1 ++ plaqWalk 2 3, false)] x U +
        (-1 * closedLoopMonomial su2FundRep
          [(0, plaqWalk 0 1 ++ backSteps (plaqWalk 2 3), false)] x U +
          (1 * closedLoopMonomial su2FundRep [(0, plaqWalk 0 1, false)] x U + 0))) = _
    rw [hsplit x U]
    ring
  · refine not_ownTermKept_append (M := loopFn su2FundRep N) (p := twoTraces) (lam := -1) (k₀ := 0)
      (l₁ := [(-1, [(0, plaqWalk 0 1 ++ plaqWalk 2 3, false)]),
        (-1, [(0, plaqWalk 0 1 ++ backSteps (plaqWalk 2 3), false)])])
      (l₂ := [(1, [(0, plaqWalk 0 1, false)])]) (by norm_num) (fun y ↦ ?_) (fun q hq hq1 ↦ ?_)
      (fun q hq ↦ ?_) ?_
    · have h1 := hsplit y.1 y.2
      change -1 * closedLoopMonomial su2FundRep [(0, plaqWalk 0 1 ++ plaqWalk 2 3, false)] y.1 y.2 +
        (-1 * closedLoopMonomial su2FundRep
          [(0, plaqWalk 0 1 ++ backSteps (plaqWalk 2 3), false)] y.1 y.2 + 0) =
        -1 * closedLoopMonomial su2FundRep twoTraces y.1 y.2 + 0
      linarith
    · have h1 : q.1 = 1 := by rw [List.mem_singleton.mp hq]
      have h2 : q.1 = -1 := by
        rcases List.mem_cons.mp hq1 with h | h
        · rw [h]
        · rw [List.mem_singleton.mp h]
      rw [h1] at h2
      norm_num at h2
    · rw [List.mem_singleton.mp hq]
      rintro ⟨mu, k, -, h⟩
      refine not_multiple_of_orders (c := 1) (c' := 1) (n := 1) (n' := 2) (mu := mu) (k := k)
        tetTrace_range_infinite one_ne_zero one_ne_zero (by norm_num) fun θ ↦ ?_
      rw [← hone (0 : Site4D N) θ, ← htwo (0 : Site4D N) θ]
      exact h (0, fun e ↦ tetElem θ e.2)
    · by_contra hcon
      push Not at hcon
      refine not_multiple_of_orders (c := 1) (c' := 0) (n := 2) (n' := 0) (mu := 0)
        (k := loopFn su2FundRep N twoTraces (0, fun e ↦ tetElem 0 e.2))
        tetTrace_range_infinite one_ne_zero two_ne_zero two_ne_zero fun θ ↦ ?_
      rw [zero_mul, zero_add, ← htwo (0 : Site4D N) θ]
      exact hcon (0, fun e ↦ tetElem θ e.2) (0, fun e ↦ tetElem 0 e.2)

end Controls

end

end Aperanton.RowsTiedToTheirOwnTerms4D
