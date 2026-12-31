/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LatticeGaugeModel4D
/-!
# The value of a word through many cells is a sum over tiles on one and two cells

Namespace `Aperanton.TheValueOfAWordThroughManyCellsIsASumOverTilesOnOneAndTwoCells4D`.

## What it binds

A line of cells, each with two letters: `p j` for a run up through the cell `j`, `q j` for a run
down. A closed word of `2 M` letters is a closed path that turns at the ends of cells. A CLOSED LAW
(`ClosedLaw`) is a function `Ψ` of these words that does not read where the word begins, and for
which the change of `Ψ`, when an arc of at most `B` letters is replaced by another arc with the same
ends and the same length, reads the rest of the word by at most `ε`.

## What it proves

1. `one_arc`, `one_hill`, `two_hills`: an arc costs the same in every word, up to `ε` (`arcCost`);
   so do `k` turns in the next cell (`hillCost`).
2. `wall_step`: moving one wall of such a place by one turn costs the same for every size of the
   place, up to `ε`. `cost_exchange`: a word with two such places, read from the lower cell and from
   the upper one, gives a linear relation between four of these costs.
3. `cost_of_tiles`: THE COST OF `k + 1` TURNS in the next cell is
   `(2 / M) (Ψ(tt) - Ψ(t)) + k (Ψ(t') - Ψ(t)) / M`, up to `(3 k + 1) ε`; `t` and `t'` turn in one of
   the two cells all the time (`tileOne`), `tt` runs up and down over both (`tileTwo`).
4. `tent_eq_sum_of_tiles`: THE FORMULA OF THE TILES. For a word that runs up through the cells
   `0, …, K`, back down, and then turns in the cell `0`:

Ψ(word) - Ψ(t 0) = ∑_{j < K} ( 2 Ψ(tt j) - Ψ(t j) - Ψ(t 0) ) / M up to 4 K^2 ε .

The bound reads the number of cells of the run and not the length `2 M` of the words, and the law is
used for arcs of at most `2 (K + 2)` letters only.
5. `run_eq_sum_of_tiles`: A RUN. The word that runs up and down over the cells `0, …, K` all the
   time, `r` times, `r (K + 1) = M`, has the value

( Ψ(t 0) + ∑_{j < K} ( 2 Ψ(tt j) - Ψ(t j) ) ) / (K + 1) up to r (4 K^2 + 1) ε .

## The proof

Statement 1 is the law itself. For statement 3, the walls of a place are four letters each, so the
cost is linear in the number of turns. The longest place is the word of the upper cell with one
place of the lower one; with `cost_exchange` for short places this fixes the slope, and its error is
the mean of `M` errors of steps. The first value comes from the word that runs up and down all the
time, because it has `M / 2` such places. Statement 4 takes the word down cell by cell and sums by
parts. A run is `r` copies of one arc, so statement 5 is `r` times statement 4.

## The row

A field on a torus, pulled back by a map that moves one coordinate and turns at the ends of cells,
reads the field in the cells of the word only. A gauge invariant function of the fields whose mixed
differences fall with the distance is a closed law of the words, `ε` its mixed difference across one
cell. The tiles read the field in one or two cells; so a function with a small slope at clean fields
is a sum of small terms, each of which reads one box, for boxes of any size.

## The constants at the values the hypotheses force

For a law that is a sum of costs of neighbouring letters `ε = 0` and the formula is exact (tested by
`proofplan_1219/vf/tiles/tent_test.cjs` on random costs). For a function of fields `ε` is at most
the number of the links in `B` cells times the fall over one cell; so `r ε` divided by the number of
the copies of a box in the torus reads the box and not the torus. The hypotheses `8 ≤ M`,
`K + 2 ≤ M` leave room for the words of the proof. `4 K^2` is `K (3 K) + K` rounded up.

## The controls

`K = 0`: both sides are zero. The forged claim leaves out that the tile on one cell is subtracted;
the number of letters in the cell `1` refutes it.

## The field it works towards

The comparison of the actions of two clean fields of a level that agree off a box, with constants
that read neither the box nor the level, for the chance of a rough place at the next level and the
exchange of outsides (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2) (root
2935).

## The names it supplies

`Arc`; `arc_append`; `ClosedLaw`; `turns`; `repeats`; `hill`; `turns_length`; `turns_add`;
`cons_turns_snoc`; `hill_length`; `TwoCells`; `two_cells_flip`; `arc_turns`; `arc_hill`;
`arc_turns_append`; `arc_append_turns`; `arc_step_turns`; `hill_append_turns`; `arcCost`;
`hillCost`; `one_arc`; `one_hill`; `two_hills`; `hill_dual`; `turns_dual`; `cost_exchange`;
`wall_step`; `linear_of_steps`; `repeats_length`; `arc_repeats_append`; `arc_repeats`;
`repeats_cost`; `cost_one_of_tile`; `LineOfCells`; `two_cells_of_line`; `rise`; `fall`; `tent`;
`rise_length`; `fall_length`; `arc_rise`; `arc_fall`; `tent_rest`; `tent_step`; `tent_sum`;
`sum_parts`; `tileOne`; `tileTwo`; `cost_of_tiles`; `tent_eq_sum_of_tiles`; `excursion`;
`arc_excursion`; `excursion_length`; `run_eq_sum_of_tiles`.

## The domain of the statements

Any type of letters with a relation for the allowed steps; words of `2 M` letters with `M` even and
at least eight.
-/

set_option autoImplicit false

namespace Aperanton.TheValueOfAWordThroughManyCellsIsASumOverTilesOnOneAndTwoCells4D



noncomputable section

open Finset

open scoped BigOperators

/-! ## Section 1. Closed words, and functions of them that change by what is changed -/

section Words

variable {Λ : Type*} {R : Λ → Λ → Prop}

/-- `Arc R a b w`: the word `w` runs from the letter `a` to the letter `b` by the steps `R`. -/
inductive Arc (R : Λ → Λ → Prop) : Λ → Λ → List Λ → Prop
  | one (a : Λ) : Arc R a a [a]
  | cons {a b c : Λ} {w : List Λ} : R a b → Arc R b c w → Arc R a c (a :: w)

theorem arc_append {a b c d : Λ} {x y : List Λ} :
    Arc R a b x → R b c → Arc R c d y → Arc R a d (x ++ y) := by
  intro hx
  induction hx with
  | one _ => exact fun h hy ↦ Arc.cons h hy
  | cons h1 _ ih => exact fun h hy ↦ Arc.cons h1 (ih h hy)

/-- **A CLOSED LAW.** `Ψ` is a function of the closed words of the length `n`: it does not read
    where the word begins, and if an arc of a word is replaced by another arc with the same ends and
    the same length, the change of `Ψ` reads the rest of the word by at most `ε`. -/
structure ClosedLaw (R : Λ → Λ → Prop) (Ψ : List Λ → ℝ) (n B : ℕ) (ε : ℝ) :
    Prop where
  turn : ∀ {a b c d : Λ} {x y : List Λ}, Arc R a b x → Arc R c d y → R b c → R d a →
    x.length + y.length = n → Ψ (x ++ y) = Ψ (y ++ x)
  swap : ∀ {a b c d c' d' : Λ} {x x' y y' : List Λ}, Arc R a b x → Arc R a b x' → Arc R c d y →
    Arc R c' d' y' → R b c → R d a → R b c' → R d' a → x.length ≤ B → x'.length = x.length →
    y'.length = y.length → x.length + y.length = n →
    |Ψ (x ++ y) - Ψ (x' ++ y) - Ψ (x ++ y') + Ψ (x' ++ y')| ≤ ε

/-- `k` turns between two letters. -/
def turns (a b : Λ) : ℕ → List Λ
  | 0 => []
  | k + 1 => a :: b :: turns a b k

/-- A word `r` times. -/
def repeats (w : List Λ) : ℕ → List Λ
  | 0 => []
  | r + 1 => w ++ repeats w r

/-- From `a` one step up, `k` turns there, and back to `b`. -/
def hill (a b c d : Λ) (k : ℕ) : List Λ := a :: (turns c d k ++ [b])

theorem turns_length (a b : Λ) (k : ℕ) : (turns a b k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (turns a b k).length + 1 + 1 = 2 * (k + 1)
    rw [ih]
    omega

theorem turns_add (a b : Λ) (k l : ℕ) : turns a b (k + l) = turns a b k ++ turns a b l := by
  induction k with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    rw [Nat.add_right_comm k 1 l]
    change a :: b :: turns a b (k + l) = a :: b :: (turns a b k ++ turns a b l)
    rw [ih]

/-- The turns read from the second letter. -/
theorem cons_turns_snoc (a b : Λ) (k : ℕ) : a :: (turns b a k ++ [b]) = turns a b (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change a :: b :: (a :: (turns b a k ++ [b])) = a :: b :: turns a b (k + 1)
    rw [ih]

theorem hill_length (a b c d : Λ) (k : ℕ) : (hill a b c d k).length = 2 * k + 2 := by
  unfold hill
  rw [List.length_cons, List.length_append, turns_length, List.length_singleton]

/-- Two cells next to each other: `a, b` are the two directions in the lower one, `c, d` those in
    the upper one. -/
structure TwoCells (R : Λ → Λ → Prop) (a b c d : Λ) : Prop where
  ab : R a b
  ba : R b a
  cd : R c d
  dc : R d c
  ac : R a c
  db : R d b

/-- The two cells seen from above. -/
theorem two_cells_flip {a b c d : Λ} (t : TwoCells R a b c d) : TwoCells R d c b a :=
  ⟨t.dc, t.cd, t.ba, t.ab, t.db, t.ac⟩

theorem arc_turns {a b : Λ} (hab : R a b) (hba : R b a) (k : ℕ) :
    Arc R a b (turns a b (k + 1)) := by
  induction k with
  | zero => exact Arc.cons hab (Arc.one b)
  | succ k ih => exact Arc.cons hab (Arc.cons hba ih)

theorem arc_hill {a b c d : Λ} (t : TwoCells R a b c d) (k : ℕ) :
    Arc R a b (hill a b c d k) := by
  cases k with
  | zero => exact Arc.cons t.ab (Arc.one b)
  | succ k => exact Arc.cons t.ac (arc_append (arc_turns t.cd t.dc k) t.db (Arc.one b))

/-- Turns before an arc from `a` to `b`. -/
theorem arc_turns_append {a b : Λ} (hab : R a b) (hba : R b a) {w : List Λ} (hw : Arc R a b w)
    (l : ℕ) : Arc R a b (turns a b l ++ w) := by
  cases l with
  | zero => exact hw
  | succ l => exact arc_append (arc_turns hab hba l) hba hw

/-- Turns after an arc from `a` to `b`. -/
theorem arc_append_turns {a b : Λ} (hab : R a b) (hba : R b a) {w : List Λ} (hw : Arc R a b w)
    (l : ℕ) : Arc R a b (w ++ turns a b l) := by
  cases l with
  | zero =>
    change Arc R a b (w ++ [])
    rw [List.append_nil]
    exact hw
  | succ l => exact arc_append hw hba (arc_turns hab hba l)

/-- A step to a letter and turns that end there. -/
theorem arc_step_turns {a c d : Λ} (hac : R a c) (hcd : R c d) (hdc : R d c) (k : ℕ) :
    Arc R a c (a :: c :: turns d c k) := by
  cases k with
  | zero => exact Arc.cons hac (Arc.one c)
  | succ k => exact Arc.cons hac (Arc.cons hcd (arc_turns hdc hcd k))

/-- A hill with its turns below, cut into two arcs. -/
theorem hill_append_turns (a b c d : Λ) (k l : ℕ) : hill a b c d (k + 1) ++ turns a b l =
    (a :: c :: turns d c k) ++ (d :: b :: turns a b l) := by
  unfold hill
  rw [← cons_turns_snoc c d k]
  simp only [List.cons_append, List.append_assoc, List.nil_append]

end Words

/-! ## Section 2. The cost of turns in a neighbouring cell -/

section Cost

variable {Λ : Type*} {R : Λ → Λ → Prop} {Ψ : List Λ → ℝ} {M B : ℕ} {ε : ℝ}

/-- What an arc of `2 (k + 1)` letters costs in a word that turns between `a` and `b`. -/
def arcCost (Ψ : List Λ → ℝ) (M : ℕ) (a b : Λ) (x : List Λ) (k : ℕ) : ℝ :=
  Ψ (x ++ turns a b (M - (k + 1))) - Ψ (turns a b M)

/-- What `k` turns in the upper cell cost in a word that turns in the lower one. -/
def hillCost (Ψ : List Λ → ℝ) (M : ℕ) (a b c d : Λ) (k : ℕ) : ℝ :=
  arcCost Ψ M a b (hill a b c d k) k

/-- An arc costs the same in every word. -/
theorem one_arc (L : ClosedLaw R Ψ (2 * M) B ε) {a b : Λ} (hab : R a b) (hba : R b a) {x : List Λ}
    {k : ℕ} (hx : Arc R a b x) (lx : x.length = 2 * (k + 1)) {e f : Λ} {y : List Λ}
    (hy : Arc R e f y) (h1 : R b e) (h2 : R f a) {m : ℕ} (hm : y.length = 2 * m) (m1 : 1 ≤ m)
    (hk : k + 1 + m = M) (hB : 2 * (k + 1) ≤ B) :
    |Ψ (x ++ y) - Ψ (turns a b (k + 1) ++ y) - arcCost Ψ M a b x k| ≤ ε := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have h := L.swap hx (arc_turns hab hba k) hy (arc_turns hab hba l) h1 h2 hba hba
    (lx.le.trans hB) (by rw [turns_length, lx]) (by rw [turns_length, hm])
    (by rw [lx, hm]; omega)
  have e1 : M - (k + 1) = l + 1 := by omega
  have e2 : turns a b (k + 1) ++ turns a b (l + 1) = turns a b M := by rw [← turns_add, hk]
  rw [e2] at h
  unfold arcCost
  rw [e1]
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  ring

/-- A hill costs the same in every word. -/
theorem one_hill (L : ClosedLaw R Ψ (2 * M) B ε) {a b c d : Λ} (t : TwoCells R a b c d) {e f : Λ}
    {y : List Λ} (hy : Arc R e f y) (h1 : R b e) (h2 : R f a) {k m : ℕ} (hm : y.length = 2 * m)
    (m1 : 1 ≤ m) (hk : k + 1 + m = M) (hB : 2 * (k + 1) ≤ B) :
    |Ψ (hill a b c d k ++ y) - Ψ (turns a b (k + 1) ++ y) - hillCost Ψ M a b c d k| ≤ ε :=
  one_arc L t.ab t.ba (arc_hill t k) ((hill_length a b c d k).trans (by omega)) hy h1 h2 hm m1 hk
    hB

/-- Two hills cost what each of them costs. -/
theorem two_hills (L : ClosedLaw R Ψ (2 * M) B ε) {a b c d : Λ} (t : TwoCells R a b c d)
    {k₁ k₂ l₁ l₂ : ℕ} (h : k₁ + 1 + (l₁ + (k₂ + 1 + l₂)) = M) (hB : 2 * (k₁ + 1) ≤ B) :
    |Ψ (hill a b c d k₁ ++ (turns a b l₁ ++ (hill a b c d k₂ ++ turns a b l₂))) -
      (Ψ (turns a b M) + hillCost Ψ M a b c d k₁ + hillCost Ψ M a b c d k₂)| ≤ ε := by
  have hz : Arc R a b (hill a b c d k₂ ++ turns a b l₂) :=
    arc_append_turns t.ab t.ba (arc_hill t k₂) l₂
  have lz : (hill a b c d k₂ ++ turns a b l₂).length = 2 * (k₂ + 1 + l₂) := by
    rw [List.length_append, hill_length, turns_length]
    omega
  have h1 := one_hill L t (arc_turns_append t.ab t.ba hz l₁) t.ba t.ba
    (m := l₁ + (k₂ + 1 + l₂)) (by rw [List.length_append, lz, turns_length]; omega) (by omega) h
    hB
  have e1 : turns a b (k₁ + 1) ++ (turns a b l₁ ++ (hill a b c d k₂ ++ turns a b l₂)) =
      turns a b (k₁ + l₁ + 1) ++ (hill a b c d k₂ ++ turns a b l₂) := by
    rw [← List.append_assoc, ← turns_add, Nat.add_right_comm k₁ 1 l₁]
  have e2 : Ψ (turns a b (k₁ + l₁ + 1) ++ (hill a b c d k₂ ++ turns a b l₂)) =
      Ψ ((hill a b c d k₂ ++ turns a b l₂) ++ turns a b (k₁ + l₁ + 1)) :=
    L.turn (arc_turns t.ab t.ba (k₁ + l₁)) hz t.ba t.ba (by rw [lz, turns_length]; omega)
  have e3 : (hill a b c d k₂ ++ turns a b l₂) ++ turns a b (k₁ + l₁ + 1) =
      hill a b c d k₂ ++ turns a b (M - (k₂ + 1)) := by
    rw [List.append_assoc, ← turns_add]
    exact congrArg (fun n ↦ hill a b c d k₂ ++ turns a b n) (by omega)
  have e4 : Ψ (hill a b c d k₂ ++ turns a b (M - (k₂ + 1))) =
      hillCost Ψ M a b c d k₂ + Ψ (turns a b M) := by
    unfold hillCost arcCost
    ring
  rw [e1, e2, e3, e4] at h1
  refine le_trans (le_of_eq (congrArg abs ?_)) h1
  ring

/-- A word with one hill, read from the upper cell. -/
theorem hill_dual (L : ClosedLaw R Ψ (2 * M) B ε) {a b c d : Λ} (t : TwoCells R a b c d) {k l : ℕ}
    (h : k + 1 + (l + 1) = M) :
    Ψ (hill a b c d (k + 1) ++ turns a b l) = Ψ (hill d c b a (l + 1) ++ turns d c k) := by
  rw [hill_append_turns, hill_append_turns]
  exact L.turn (arc_step_turns t.ac t.cd t.dc k) (arc_step_turns t.db t.ba t.ab l) t.cd t.ba
    (by simp only [List.length_cons, turns_length]; omega)

/-- The turns read from the second letter have the same value. -/
theorem turns_dual (L : ClosedLaw R Ψ (2 * M) B ε) {a b : Λ} (hab : R a b) (hba : R b a)
    (hM : 1 ≤ M) : Ψ (turns a b M) = Ψ (turns b a M) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hy : Arc R b b (turns b a m ++ [b]) := by
    cases m with
    | zero => exact Arc.one b
    | succ m => exact arc_append (arc_turns hba hab m) hab (Arc.one b)
  have h := L.turn (Arc.one a) hy hab hba (by
    rw [List.length_append, turns_length, List.length_singleton, List.length_singleton]
    omega)
  have e1 : [a] ++ (turns b a m ++ [b]) = turns a b (m + 1) := cons_turns_snoc a b m
  have e2 : (turns b a m ++ [b]) ++ [a] = turns b a (m + 1) := by
    rw [List.append_assoc, turns_add b a m 1]
    rfl
  rw [e1, e2] at h
  exact h

/-- **THE EXCHANGE BETWEEN TWO CELLS**: a word with two hills, read from the lower cell and from the
    upper one. -/
theorem cost_exchange (L : ClosedLaw R Ψ (2 * M) B ε) {a b c d : Λ} (t : TwoCells R a b c d)
    {k₁ k₂ l₁ l₂ : ℕ} (h : k₁ + 1 + (k₂ + 1) + (l₁ + 1) + (l₂ + 1) = M)
    (hB₁ : 2 * (k₁ + 1 + 1) ≤ B) (hB₂ : 2 * (l₁ + 1 + 1) ≤ B) :
    |hillCost Ψ M a b c d (k₁ + 1) + hillCost Ψ M a b c d (k₂ + 1) -
      hillCost Ψ M a b c d (M - (l₁ + 1)) - hillCost Ψ M a b c d (M - (l₂ + 1)) +
        (Ψ (turns c d M) - Ψ (turns a b M))| ≤ 2 * ε := by
  have h1 := two_hills L t (k₁ := k₁ + 1) (k₂ := k₂ + 1) (l₁ := l₁) (l₂ := l₂) (by omega)
    hB₁
  have h2 := two_hills L (two_cells_flip t) (k₁ := l₁ + 1) (k₂ := l₂ + 1) (l₁ := k₂) (l₂ := k₁)
    (by omega) hB₂
  have e1 : hill a b c d (k₁ + 1) ++ (turns a b l₁ ++ (hill a b c d (k₂ + 1) ++ turns a b l₂)) =
      (a :: c :: turns d c k₁) ++ ((d :: b :: turns a b l₁) ++
        ((a :: c :: turns d c k₂) ++ (d :: b :: turns a b l₂))) := by
    rw [← List.append_assoc, hill_append_turns, hill_append_turns, List.append_assoc]
  have e2 : hill d c b a (l₁ + 1) ++ (turns d c k₂ ++ (hill d c b a (l₂ + 1) ++ turns d c k₁)) =
      ((d :: b :: turns a b l₁) ++ ((a :: c :: turns d c k₂) ++ (d :: b :: turns a b l₂))) ++
        (a :: c :: turns d c k₁) := by
    rw [← List.append_assoc, hill_append_turns, hill_append_turns]
    simp only [List.append_assoc]
  have a1 : Arc R a c (a :: c :: turns d c k₁) := arc_step_turns t.ac t.cd t.dc k₁
  have a2 : Arc R d b ((d :: b :: turns a b l₁) ++
      ((a :: c :: turns d c k₂) ++ (d :: b :: turns a b l₂))) :=
    arc_append (arc_step_turns t.db t.ba t.ab l₁) t.ba
      (arc_append (arc_step_turns t.ac t.cd t.dc k₂) t.cd (arc_step_turns t.db t.ba t.ab l₂))
  have e3 := L.turn a1 a2 t.cd t.ba (by
    simp only [List.length_append, List.length_cons, turns_length]
    omega)
  rw [e1, e3, ← e2] at h1
  have g : ∀ {k l : ℕ}, k + 1 + (l + 1) = M → hillCost Ψ M d c b a (l + 1) =
      hillCost Ψ M a b c d (M - (l + 1)) + Ψ (turns a b M) - Ψ (turns c d M) := by
    intro k l hkl
    have e4 := hill_dual L t hkl
    have e5 : M - (l + 1) = k + 1 := by omega
    have e6 : M - (l + 1 + 1) = k := by omega
    have e7 : M - (k + 1 + 1) = l := by omega
    unfold hillCost arcCost
    rw [e5, e6, e7, e4, turns_dual L t.dc t.cd (by omega)]
    ring
  rw [g (k := k₁ + (k₂ + 1) + l₂ + 1) (l := l₁) (by omega),
    g (k := k₁ + (k₂ + 1) + l₁ + 1) (l := l₂) (by omega), turns_dual L t.dc t.cd (by omega)] at h2
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith only [h3.2, h4.1], by linarith only [h3.1, h4.2]⟩

/-- **MOVING ONE WALL** of a hill by one turn costs the same for every size of the hill. -/
theorem wall_step (L : ClosedLaw R Ψ (2 * M) B ε) {a b c d : Λ} (t : TwoCells R a b c d)
    (hB : 4 ≤ B) {i j : ℕ} (hi : i + 3 ≤ M) (hj : j + 3 ≤ M) :
    |hillCost Ψ M a b c d (i + 2) - hillCost Ψ M a b c d (i + 1) -
      (hillCost Ψ M a b c d (j + 2) - hillCost Ψ M a b c d (j + 1))| ≤ ε := by
  have x1 : Arc R d b [d, c, d, b] :=
    Arc.cons t.dc (Arc.cons t.cd (Arc.cons t.db (Arc.one b)))
  have x2 : Arc R d b [d, b, a, b] :=
    Arc.cons t.db (Arc.cons t.ba (Arc.cons t.ab (Arc.one b)))
  have ye : ∀ n k : ℕ, Arc R a c (turns a b n ++ (a :: c :: turns d c k)) := by
    intro n k
    cases n with
    | zero => exact arc_step_turns t.ac t.cd t.dc k
    | succ n => exact arc_append (arc_turns t.ab t.ba n) t.ba (arc_step_turns t.ac t.cd t.dc k)
  have yl : ∀ n k : ℕ, (turns a b n ++ (a :: c :: turns d c k)).length = 2 * n + 2 * k + 2 := by
    intro n k
    rw [List.length_append, List.length_cons, List.length_cons, turns_length, turns_length]
    omega
  have key : ∀ k : ℕ, k + 3 ≤ M → hillCost Ψ M a b c d (k + 2) - hillCost Ψ M a b c d (k + 1) =
      Ψ ([d, c, d, b] ++ (turns a b (M - (k + 2 + 1)) ++ (a :: c :: turns d c k))) -
        Ψ ([d, b, a, b] ++ (turns a b (M - (k + 2 + 1)) ++ (a :: c :: turns d c k))) := by
    intro k hk
    obtain ⟨n, hn⟩ : ∃ n, M = k + 3 + n := ⟨M - (k + 3), by omega⟩
    have e1 : M - (k + 2 + 1) = n := by omega
    have e2 : M - (k + 1 + 1) = n + 1 := by omega
    have e4 : hill a b c d (k + 2) ++ turns a b n =
        (a :: c :: turns d c k) ++ ([d, c, d, b] ++ turns a b n) := by
      have e0 : turns d c 1 = [d, c] := rfl
      rw [show k + 2 = k + 1 + 1 from rfl, hill_append_turns, turns_add d c k 1, e0]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
    have e5 : hill a b c d (k + 1) ++ turns a b (n + 1) =
        (a :: c :: turns d c k) ++ ([d, b, a, b] ++ turns a b n) := by
      rw [hill_append_turns]
      rfl
    have r : ∀ x : List Λ, Arc R d b x → x.length = 4 →
        Ψ ((a :: c :: turns d c k) ++ (x ++ turns a b n)) =
          Ψ (x ++ (turns a b n ++ (a :: c :: turns d c k))) := by
      intro x hx lx
      have hz : Arc R d b (x ++ turns a b n) := by
        cases n with
        | zero =>
          change Arc R d b (x ++ [])
          rw [List.append_nil]
          exact hx
        | succ n => exact arc_append hx t.ba (arc_turns t.ab t.ba n)
      have h := L.turn (arc_step_turns t.ac t.cd t.dc k) hz t.cd t.ba (by
        rw [List.length_append, lx, List.length_cons, List.length_cons, turns_length,
          turns_length]
        omega)
      exact h.trans (congrArg Ψ (List.append_assoc _ _ _))
    unfold hillCost arcCost
    rw [e1, e2, e4, e5, r _ x1 rfl, r _ x2 rfl]
    ring
  have h := L.swap x1 x2 (ye (M - (i + 2 + 1)) i) (ye (M - (j + 2 + 1)) j) t.ba t.cd t.ba t.cd hB
    rfl (by rw [yl, yl]; omega) (by
      rw [yl]
      change 4 + (2 * (M - (i + 2 + 1)) + 2 * i + 2) = 2 * M
      omega)
  rw [key i hi, key j hj]
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  ring

end Cost

/-! ## Section 3. The cost is linear in the number of turns -/

section Linear

/-- A function with nearly equal steps, that satisfies the exchange between two cells once, is
    linear with the slope `δ / M`. The error of the slope is a mean of the errors of the steps. -/
theorem linear_of_steps {F : ℕ → ℝ} {M : ℕ} {δ ε : ℝ} (hM : 8 ≤ M)
    (h1 : ∀ i j : ℕ, i + 3 ≤ M → j + 3 ≤ M →
      |F (i + 2) - F (i + 1) - (F (j + 2) - F (j + 1))| ≤ ε)
    (h2 : |F 1 + F 1 - F (M - 1) - F 3 + δ| ≤ 2 * ε) {k : ℕ} (hk : k + 2 ≤ M) :
    |F (k + 1) - F 1 - k * (δ / M)| ≤ 3 * k * ε := by
  obtain ⟨s, hs⟩ : ∃ s, s = F 2 - F 1 := ⟨_, rfl⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h1 0 0 (by omega) (by omega))
  have step : ∀ i, i + 3 ≤ M → |F (i + 1 + 1) - F (i + 1) - s| ≤ ε := by
    intro i hi
    rw [hs]
    exact h1 i 0 hi (by omega)
  have line : ∀ i : ℕ, i + 2 ≤ M → |F (i + 1) - F 1 - i * s| ≤ i * ε := by
    intro i
    induction i with
    | zero =>
      intro _
      exact le_of_eq (by
        rw [Nat.cast_zero, zero_mul, zero_mul, Nat.zero_add, sub_self, sub_zero, abs_zero])
    | succ i ih =>
      intro hi
      have h3 := abs_le.mp (ih (by omega))
      have h4 := abs_le.mp (step i (by omega))
      rw [Nat.cast_add, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith only [h3.1, h4.1], by linarith only [h3.2, h4.2]⟩
  have hM0 : (8 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hMp : (0 : ℝ) < M := by linarith only [hM0]
  -- the slope
  obtain ⟨m, hm⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  have e1 : M - 1 = m + 1 := by omega
  rw [e1] at h2
  have h3 := abs_le.mp h2
  have h4 := abs_le.mp (line m (by omega))
  have h5 : |F 3 - F 1 - ((2 : ℕ) : ℝ) * s| ≤ ((2 : ℕ) : ℝ) * ε := line 2 (by omega)
  rw [Nat.cast_ofNat] at h5
  have h6 := abs_le.mp h5
  have hm' : (m : ℝ) = M - 2 := by
    rw [hm, Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right]
  rw [hm'] at h4
  have h7 : 0 ≤ (M : ℝ) * ε - 8 * ε := by
    have h8 := mul_le_mul_of_nonneg_right hM0 hε
    linarith only [h8]
  have h8 : |(M : ℝ) * s - δ| ≤ M * (2 * ε) :=
    abs_le.mpr ⟨by linarith only [h3.2, h4.2, h6.2, h7, hε],
      by linarith only [h3.1, h4.1, h6.1, h7, hε]⟩
  have h9 : |s - δ / M| ≤ 2 * ε := by
    have h10 : (M : ℝ) * s - δ = M * (s - δ / M) := by
      rw [mul_sub, mul_div_cancel₀ δ hMp.ne']
    rw [h10, abs_mul, abs_of_pos hMp] at h8
    exact le_of_mul_le_mul_left h8 hMp
  have h10 : |(k : ℝ) * (s - δ / M)| ≤ k * (2 * ε) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg k)
  have h11 : F (k + 1) - F 1 - k * (δ / M) =
      (F (k + 1) - F 1 - k * s) + k * (s - δ / M) := by ring
  rw [h11]
  refine (abs_add_le _ _).trans ((add_le_add (line k hk) h10).trans (le_of_eq ?_))
  ring

end Linear

/-! ## Section 4. The tile on two cells -/

section Tile

variable {Λ : Type*} {R : Λ → Λ → Prop} {Ψ : List Λ → ℝ} {M B : ℕ} {ε : ℝ}

theorem repeats_length (w : List Λ) (r : ℕ) : (repeats w r).length = r * w.length := by
  induction r with
  | zero => exact (Nat.zero_mul _).symm
  | succ r ih =>
    change (w ++ repeats w r).length = (r + 1) * w.length
    rw [List.length_append, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem arc_repeats_append {a b : Λ} (hba : R b a) {w v : List Λ} (hw : Arc R a b w)
    (hv : Arc R a b v) (r : ℕ) : Arc R a b (repeats w r ++ v) := by
  induction r with
  | zero => exact hv
  | succ r ih =>
    change Arc R a b ((w ++ repeats w r) ++ v)
    rw [List.append_assoc]
    exact arc_append hw hba ih

theorem arc_repeats {a b : Λ} (hba : R b a) {w : List Λ} (hw : Arc R a b w) (r : ℕ) :
    Arc R a b (repeats w (r + 1)) := by
  induction r with
  | zero =>
    change Arc R a b (w ++ [])
    rw [List.append_nil]
    exact hw
  | succ r ih => exact arc_append hw hba ih

/-- A word that repeats an arc costs the number of its copies times one of them. -/
theorem repeats_cost (L : ClosedLaw R Ψ (2 * M) B ε) {a b : Λ} (hab : R a b) (hba : R b a)
    {x : List Λ} {k : ℕ} (hx : Arc R a b x) (lx : x.length = 2 * (k + 1)) (hM : k + 2 ≤ M)
    (hB : 2 * (k + 1) ≤ B) (r : ℕ) (hr : r * (k + 1) ≤ M) :
    |Ψ (repeats x r ++ turns a b (M - r * (k + 1))) - Ψ (turns a b M) - r * arcCost Ψ M a b x k| ≤
      r * ε := by
  induction r with
  | zero =>
    have e : repeats x 0 ++ turns a b (M - 0 * (k + 1)) = turns a b M :=
      congrArg (fun i ↦ ([] : List Λ) ++ turns a b i) (show M - 0 * (k + 1) = M by omega)
    exact le_of_eq (by
      rw [e, Nat.cast_zero, zero_mul, zero_mul, sub_self, sub_zero, abs_zero])
  | succ r ih =>
    have es : (r + 1) * (k + 1) = r * (k + 1) + (k + 1) := Nat.succ_mul r (k + 1)
    obtain ⟨n, hn⟩ : ∃ n, M = r * (k + 1) + (k + 1) + n := ⟨M - (r * (k + 1) + (k + 1)), by omega⟩
    have e1 : M - (r + 1) * (k + 1) = n := by omega
    have e2 : n + (k + 1) = M - r * (k + 1) := by omega
    have hr1 : n = 0 → 0 < r := fun h0 ↦ by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h, Nat.zero_mul] at hn
        omega
      · exact h
    have hy : Arc R a b (repeats x r ++ turns a b n) := by
      cases n with
      | zero =>
        change Arc R a b (repeats x r ++ [])
        rw [List.append_nil]
        obtain ⟨r', e⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hr1 rfl; omega⟩
        rw [e]
        exact arc_repeats hba hx r'
      | succ n => exact arc_repeats_append hba hx (arc_turns hab hba n) r
    have ly : (repeats x r ++ turns a b n).length = 2 * (r * (k + 1) + n) := by
      rw [List.length_append, repeats_length, lx, turns_length, Nat.mul_left_comm, ← Nat.mul_add]
    have m1 : 1 ≤ r * (k + 1) + n := by omega
    have h1 := one_arc L hab hba hx lx hy hba hba ly m1 (by omega) hB
    have e3 : Ψ (turns a b (k + 1) ++ (repeats x r ++ turns a b n)) =
        Ψ ((repeats x r ++ turns a b n) ++ turns a b (k + 1)) :=
      L.turn (arc_turns hab hba k) hy hba hba (by rw [ly, turns_length]; omega)
    have e4 : (repeats x r ++ turns a b n) ++ turns a b (k + 1) =
        repeats x r ++ turns a b (M - r * (k + 1)) := by
      rw [List.append_assoc, ← turns_add, e2]
    have e5 : repeats x (r + 1) ++ turns a b (M - (r + 1) * (k + 1)) =
        x ++ (repeats x r ++ turns a b n) := by
      rw [e1]
      exact List.append_assoc _ _ _
    rw [e3, e4] at h1
    have h2 := abs_le.mp h1
    have h3 := abs_le.mp (ih (by omega))
    rw [e5, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith only [h2.1, h3.1], by linarith only [h2.2, h3.2]⟩

/-- **THE COST OF ONE TURN FROM THE TILE ON TWO CELLS.** -/
theorem cost_one_of_tile (L : ClosedLaw R Ψ (2 * M) B ε) {a b c d : Λ} (t : TwoCells R a b c d)
    {m : ℕ} (hM : M = 2 * m) (h8 : 8 ≤ M) (hB : 4 ≤ B) :
    |hillCost Ψ M a b c d 1 -
      2 / M * (Ψ (repeats (hill a b c d 1) m) - Ψ (turns a b M))| ≤ ε := by
  have h1 := repeats_cost L t.ab t.ba (k := 1) (arc_hill t 1) (hill_length a b c d 1) (by omega)
    hB m (by omega)
  have e0 : M - m * (1 + 1) = 0 := by omega
  have e1 : repeats (hill a b c d 1) m ++ turns a b (M - m * (1 + 1)) =
      repeats (hill a b c d 1) m := by
    rw [e0]
    exact List.append_nil _
  rw [e1] at h1
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have e2 : (2 : ℝ) / M = 1 / m := by
    rw [hM, Nat.cast_mul, Nat.cast_ofNat, ← div_div, div_self (two_ne_zero' ℝ)]
  have e3 : (m : ℝ) * (hillCost Ψ M a b c d 1 -
      2 / M * (Ψ (repeats (hill a b c d 1) m) - Ψ (turns a b M))) =
      -(Ψ (repeats (hill a b c d 1) m) - Ψ (turns a b M) - m * hillCost Ψ M a b c d 1) := by
    rw [e2, mul_sub, ← mul_assoc, mul_one_div_cancel hm.ne', one_mul]
    ring
  refine le_of_mul_le_mul_left ?_ hm
  calc (m : ℝ) * |hillCost Ψ M a b c d 1 -
        2 / M * (Ψ (repeats (hill a b c d 1) m) - Ψ (turns a b M))|
      = |(m : ℝ) * (hillCost Ψ M a b c d 1 -
        2 / M * (Ψ (repeats (hill a b c d 1) m) - Ψ (turns a b M)))| := by
        rw [abs_mul, abs_of_pos hm]
    _ = |Ψ (repeats (hill a b c d 1) m) - Ψ (turns a b M) - m * hillCost Ψ M a b c d 1| := by
        rw [e3, abs_neg]
    _ ≤ m * ε := h1

end Tile

/-! ## Section 5. A word that runs through many cells and back -/

section Tent

variable {Λ : Type*} {R : Λ → Λ → Prop} {Ψ : List Λ → ℝ} {M B : ℕ} {ε : ℝ} {p q : ℕ → Λ}

/-- A line of cells: `p j` and `q j` are the two directions in the cell `j`. -/
structure LineOfCells (R : Λ → Λ → Prop) (p q : ℕ → Λ) : Prop where
  up : ∀ j, R (p j) (p (j + 1))
  down : ∀ j, R (q (j + 1)) (q j)
  top : ∀ j, R (p j) (q j)
  low : ∀ j, R (q j) (p j)

theorem two_cells_of_line (C : LineOfCells R p q) (j : ℕ) :
    TwoCells R (p j) (q j) (p (j + 1)) (q (j + 1)) :=
  ⟨C.top j, C.low j, C.top (j + 1), C.low (j + 1), C.up j, C.down j⟩

/-- Up through the cells `0, …, j - 1`. -/
def rise (p : ℕ → Λ) : ℕ → List Λ
  | 0 => []
  | j + 1 => rise p j ++ [p j]

/-- Down through the cells `j - 1, …, 0`. -/
def fall (q : ℕ → Λ) : ℕ → List Λ
  | 0 => []
  | j + 1 => q j :: fall q j

/-- **`tent`.** Up through the cells `0, …, j - 1`, then the word `w`, down again, and `a` turns in
    the cell `0`. -/
def tent (p q : ℕ → Λ) (j a : ℕ) (w : List Λ) : List Λ :=
  rise p j ++ (w ++ (fall q j ++ turns (p 0) (q 0) a))

theorem rise_length (p : ℕ → Λ) (j : ℕ) : (rise p j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (rise p j ++ [p j]).length = j + 1
    rw [List.length_append, ih, List.length_singleton]

theorem fall_length (q : ℕ → Λ) (j : ℕ) : (fall q j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (fall q j).length + 1 = j + 1
    rw [ih]

theorem arc_rise (C : LineOfCells R p q) (j : ℕ) : Arc R (p 0) (p j) (rise p (j + 1)) := by
  induction j with
  | zero => exact Arc.one (p 0)
  | succ j ih => exact arc_append ih (C.up j) (Arc.one (p (j + 1)))

theorem arc_fall (C : LineOfCells R p q) (j : ℕ) : Arc R (q j) (q 0) (fall q (j + 1)) := by
  induction j with
  | zero => exact Arc.one (q 0)
  | succ j ih => exact Arc.cons (C.down j) ih

/-- The rest of the word round the cell `j`, read from there: one arc with the same ends for every
    word that stands in the cell `j`. -/
theorem tent_rest (L : ClosedLaw R Ψ (2 * M) B ε) (C : LineOfCells R p q) (j a : ℕ) :
    ∃ (y : List Λ) (e f : Λ), Arc R e f y ∧ R (q j) e ∧ R f (p j) ∧
      y.length = 2 * (j + (a + 1)) ∧ ∀ w, Arc R (p j) (q j) w →
        w.length + 2 * (j + (a + 1)) = 2 * M → Ψ (tent p q j (a + 1) w) = Ψ (w ++ y) := by
  have ha := arc_turns (C.top 0) (C.low 0) a
  cases j with
  | zero =>
    refine ⟨turns (p 0) (q 0) (a + 1), p 0, q 0, ha, C.low 0, C.low 0, ?_, fun w _ _ ↦ rfl⟩
    rw [turns_length, Nat.zero_add]
  | succ j =>
    refine ⟨fall q (j + 1) ++ (turns (p 0) (q 0) (a + 1) ++ rise p (j + 1)), q j, p j, ?_,
      C.down j, C.up j, ?_, fun w hw hl ↦ ?_⟩
    · exact arc_append (arc_fall C j) (C.low 0) (arc_append ha (C.low 0) (arc_rise C j))
    · rw [List.length_append, List.length_append, rise_length, fall_length, turns_length]
      omega
    · have hz : Arc R (p (j + 1)) (q 0)
          (w ++ (fall q (j + 1) ++ turns (p 0) (q 0) (a + 1))) :=
        arc_append hw (C.down j) (arc_append (arc_fall C j) (C.low 0) ha)
      have h := L.turn (arc_rise C j) hz (C.up j) (C.low 0) (by
        rw [List.length_append, List.length_append, rise_length, fall_length, turns_length]
        omega)
      refine h.trans (congrArg Ψ ?_)
      simp only [List.append_assoc]

/-- Taking the word down by one cell. -/
theorem tent_step (L : ClosedLaw R Ψ (2 * M) B ε) (C : LineOfCells R p q) {j k a : ℕ}
    (h : k + 1 + (j + (a + 1)) = M) (hB : 2 * (k + 1) ≤ B) :
    |Ψ (tent p q (j + 1) (a + 1) (turns (p (j + 1)) (q (j + 1)) k)) -
      Ψ (tent p q j (a + 1) (turns (p j) (q j) (k + 1))) -
        hillCost Ψ M (p j) (q j) (p (j + 1)) (q (j + 1)) k| ≤ ε := by
  obtain ⟨y, e, f, hy, h1, h2, ly, hw⟩ := tent_rest L C j a
  have t := two_cells_of_line C j
  have e1 : tent p q (j + 1) (a + 1) (turns (p (j + 1)) (q (j + 1)) k) =
      tent p q j (a + 1) (hill (p j) (q j) (p (j + 1)) (q (j + 1)) k) := by
    unfold tent hill
    change (rise p j ++ [p j]) ++ (turns (p (j + 1)) (q (j + 1)) k ++
      ((q j :: fall q j) ++ turns (p 0) (q 0) (a + 1))) = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [e1, hw _ (arc_hill t k) (by rw [hill_length]; omega),
    hw _ (arc_turns t.ab t.ba k) (by rw [turns_length]; omega)]
  exact one_hill L t hy h1 h2 ly (by omega) h hB

/-- The whole word, one cell after the other. -/
theorem tent_sum (L : ClosedLaw R Ψ (2 * M) B ε) (C : LineOfCells R p q) {K a : ℕ}
    (h : K + 1 + (a + 1) = M) (hB : 2 * (K + 1) ≤ B) : ∀ i, i ≤ K →
    |Ψ (tent p q i (a + 1) (turns (p i) (q i) (K - i + 1))) - Ψ (turns (p 0) (q 0) M) -
      ∑ j ∈ range i, hillCost Ψ M (p j) (q j) (p (j + 1)) (q (j + 1)) (K - j)| ≤ i * ε := by
  intro i
  induction i with
  | zero =>
    intro _
    have e : tent p q 0 (a + 1) (turns (p 0) (q 0) (K - 0 + 1)) = turns (p 0) (q 0) M := by
      change turns (p 0) (q 0) (K - 0 + 1) ++ turns (p 0) (q 0) (a + 1) = _
      rw [← turns_add]
      exact congrArg (turns (p 0) (q 0)) (by omega)
    exact le_of_eq (by
      rw [e, sum_range_zero, Nat.cast_zero, zero_mul, sub_self, sub_zero, abs_zero])
  | succ i ih =>
    intro hi
    have h1 := abs_le.mp (ih (by omega))
    have h2 := abs_le.mp (tent_step L C (j := i) (k := K - i) (a := a) (by omega) (by omega))
    have e : K - (i + 1) + 1 = K - i := by omega
    rw [e, sum_range_succ, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩

/-- Summation by parts. -/
theorem sum_parts (T : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ range K, ((K : ℝ) - 1 - j) * (T (j + 1) - T j) = ∑ j ∈ range K, (T j - T 0) := by
  induction K with
  | zero => rw [sum_range_zero, sum_range_zero]
  | succ K ih =>
    have h1 : ∑ j ∈ range K, (((K + 1 : ℕ) : ℝ) - 1 - j) * (T (j + 1) - T j) =
        ∑ j ∈ range K, ((K : ℝ) - 1 - j) * (T (j + 1) - T j) +
          ∑ j ∈ range K, (T (j + 1) - T j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [sum_range_succ, sum_range_succ, h1, ih, sum_range_sub, Nat.cast_add, Nat.cast_one]
    ring

end Tent

/-! ## Section 6. The value of a word that runs through many cells -/

section Main

variable {Λ : Type*} {R : Λ → Λ → Prop} {Ψ : List Λ → ℝ} {M B : ℕ} {ε : ℝ} {p q : ℕ → Λ}

/-- The word that turns in the cell `j` all the time. -/
def tileOne (p q : ℕ → Λ) (M j : ℕ) : List Λ := turns (p j) (q j) M

/-- The word that runs up and down over the cells `j` and `j + 1` all the time. -/
def tileTwo (p q : ℕ → Λ) (m j : ℕ) : List Λ :=
  repeats (hill (p j) (q j) (p (j + 1)) (q (j + 1)) 1) m

/-- **THE COST OF `k + 1` TURNS IN THE NEXT CELL**, from the tiles. -/
theorem cost_of_tiles (L : ClosedLaw R Ψ (2 * M) B ε) (C : LineOfCells R p q) {m : ℕ}
    (hM : M = 2 * m) (h8 : 8 ≤ M) (hB : 4 ≤ B) (j : ℕ) {k : ℕ} (hk : k + 2 ≤ M) :
    |hillCost Ψ M (p j) (q j) (p (j + 1)) (q (j + 1)) (k + 1) -
      (2 / M * (Ψ (tileTwo p q m j) - Ψ (tileOne p q M j)) +
        k * ((Ψ (tileOne p q M (j + 1)) - Ψ (tileOne p q M j)) / M))| ≤ (3 * k + 1) * ε := by
  have t := two_cells_of_line C j
  have h0 := cost_exchange L t (k₁ := 0) (k₂ := 0) (l₁ := 0) (l₂ := M - 4) (by omega) hB hB
  have e1 : M - (0 + 1) = M - 1 := by omega
  have e2 : M - (M - 4 + 1) = 3 := by omega
  rw [e1, e2, Nat.zero_add] at h0
  have h1 := linear_of_steps (F := hillCost Ψ M (p j) (q j) (p (j + 1)) (q (j + 1)))
    (δ := Ψ (tileOne p q M (j + 1)) - Ψ (tileOne p q M j)) (ε := ε) h8
    (fun i i' hi hi' ↦ wall_step L t hB hi hi') h0 hk
  have h2 : |hillCost Ψ M (p j) (q j) (p (j + 1)) (q (j + 1)) 1 -
      2 / M * (Ψ (tileTwo p q m j) - Ψ (tileOne p q M j))| ≤ ε := cost_one_of_tile L t hM h8 hB
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith only [h3.1, h4.1], by linarith only [h3.2, h4.2]⟩

/-- **THE FORMULA OF THE TILES.** `Ψ` is a closed law on words of `2 M` letters over a line of
    cells. The word runs up through the cells `0, …, K`, back down, and then turns in the cell `0`.
    Its value is that of the word that turns in the cell `0` all the time, plus the sum over the
    cells `j < K` of `(2 Ψ(the tile on j, j + 1) - Ψ(the tile on j) - Ψ(the tile on 0)) / M`, up to
    `4 K ^ 2 ε`. -/
theorem tent_eq_sum_of_tiles (L : ClosedLaw R Ψ (2 * M) B ε) (C : LineOfCells R p q) {m K : ℕ}
    (hM : M = 2 * m) (h8 : 8 ≤ M) (hK : K + 2 ≤ M) (hB : 2 * (K + 2) ≤ B) (hε : 0 ≤ ε) :
    |Ψ (tent p q K (M - (K + 1)) (turns (p K) (q K) 1)) - Ψ (tileOne p q M 0) -
      ∑ j ∈ range K, (2 * Ψ (tileTwo p q m j) - Ψ (tileOne p q M j) - Ψ (tileOne p q M 0)) / M| ≤
        4 * (K : ℝ) ^ 2 * ε := by
  obtain ⟨a, ha⟩ : ∃ a, M = K + 1 + (a + 1) := ⟨M - (K + 2), by omega⟩
  have h1 := tent_sum L C ha.symm (by omega) K le_rfl
  have e1 : M - (K + 1) = a + 1 := by omega
  rw [Nat.sub_self, Nat.zero_add] at h1
  rw [e1]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ j, c j =
      hillCost Ψ M (p j) (q j) (p (j + 1)) (q (j + 1)) (K - j) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ j, g j =
      2 / M * (Ψ (tileTwo p q m j) - Ψ (tileOne p q M j)) +
        ((K : ℝ) - 1 - j) * ((Ψ (tileOne p q M (j + 1)) - Ψ (tileOne p q M j)) / M) :=
    ⟨_, fun _ ↦ rfl⟩
  have h2 : ∀ j ∈ range K, |c j - g j| ≤ 3 * K * ε := by
    intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨k, hk⟩ : ∃ k, K = j + k + 1 := ⟨K - j - 1, by omega⟩
    have e2 : K - j = k + 1 := by omega
    have e3 : (K : ℝ) - 1 - j = k := by
      rw [hk, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring
    rw [hc, hg, e2, e3]
    refine (cost_of_tiles L C hM h8 (by omega) j (k := k) (by omega)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hε
    have e4 : (K : ℝ) = j + k + 1 := by rw [hk, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith only [e4, h3]
  have h3 : |∑ j ∈ range K, c j - ∑ j ∈ range K, g j| ≤ K * (3 * K * ε) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h2).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
  have h4 : ∑ j ∈ range K, g j = ∑ j ∈ range K,
      (2 * Ψ (tileTwo p q m j) - Ψ (tileOne p q M j) - Ψ (tileOne p q M 0)) / M := by
    have h5 := sum_parts (fun j ↦ Ψ (tileOne p q M j)) K
    have h6 : ∑ j ∈ range K, g j =
        ∑ j ∈ range K, 2 / M * (Ψ (tileTwo p q m j) - Ψ (tileOne p q M j)) +
          (∑ j ∈ range K, ((K : ℝ) - 1 - j) *
            (Ψ (tileOne p q M (j + 1)) - Ψ (tileOne p q M j))) / M := by
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hg]
      ring
    rw [h6, h5, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have h5 : ∑ j ∈ range K, hillCost Ψ M (p j) (q j) (p (j + 1)) (q (j + 1)) (K - j) =
      ∑ j ∈ range K, c j := sum_congr rfl fun j _ ↦ (hc j).symm
  rw [h5] at h1
  rw [← h4]
  have h6 : (K : ℝ) * ε ≤ (K : ℝ) ^ 2 * ε := by
    refine mul_le_mul_of_nonneg_right ?_ hε
    have h7 : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
    calc (K : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h7
      _ = (K : ℝ) ^ 2 := Nat.cast_pow K 2
  have h7 := abs_le.mp h1
  have h8' := abs_le.mp h3
  change -((K : ℝ) * ε) ≤ Ψ (tent p q K (a + 1) (turns (p K) (q K) 1)) - Ψ (tileOne p q M 0) -
    ∑ j ∈ range K, c j ∧ Ψ (tent p q K (a + 1) (turns (p K) (q K) 1)) - Ψ (tileOne p q M 0) -
      ∑ j ∈ range K, c j ≤ (K : ℝ) * ε at h7
  exact abs_le.mpr ⟨by linarith only [h6, h7.1, h8'.1], by linarith only [h6, h7.2, h8'.2]⟩

/-- Up through the cells `0, …, K` and back down: `2 (K + 1)` letters. -/
def excursion (p q : ℕ → Λ) (K : ℕ) : List Λ :=
  rise p K ++ (turns (p K) (q K) 1 ++ fall q K)

theorem arc_excursion (C : LineOfCells R p q) (K : ℕ) : Arc R (p 0) (q 0) (excursion p q K) := by
  cases K with
  | zero => exact Arc.cons (C.top 0) (Arc.one (q 0))
  | succ K =>
    exact arc_append (arc_rise C K) (C.up K) (arc_append
      (arc_turns (C.top (K + 1)) (C.low (K + 1)) 0) (C.down K) (arc_fall C K))

theorem excursion_length (p q : ℕ → Λ) (K : ℕ) : (excursion p q K).length = 2 * (K + 1) := by
  unfold excursion
  rw [List.length_append, List.length_append, rise_length, fall_length, turns_length]
  omega

/-- **THE FORMULA FOR A RUN.** The word that runs up and down over the cells `0, …, K` all the time,
    `r` times, has the value `(Ψ(t 0) + ∑_{j < K} (2 Ψ(tt j) - Ψ(t j))) / (K + 1)`, up to
    `r (4 K ^ 2 + 1) ε`. -/
theorem run_eq_sum_of_tiles (L : ClosedLaw R Ψ (2 * M) B ε) (C : LineOfCells R p q) {m K r : ℕ}
    (hM : M = 2 * m) (h8 : 8 ≤ M) (hK : K + 2 ≤ M) (hB : 2 * (K + 2) ≤ B) (hr : r * (K + 1) = M)
    (hε : 0 ≤ ε) :
    |Ψ (repeats (excursion p q K) r) - (Ψ (tileOne p q M 0) +
      ∑ j ∈ range K, (2 * Ψ (tileTwo p q m j) - Ψ (tileOne p q M j))) / ((K : ℝ) + 1)| ≤
        r * ((4 * (K : ℝ) ^ 2 + 1) * ε) := by
  have h1 := repeats_cost L (C.top 0) (C.low 0) (arc_excursion C K) (excursion_length p q K)
    (by omega) (by omega) r hr.le
  have e0 : M - r * (K + 1) = 0 := by omega
  have e1 : repeats (excursion p q K) r ++ turns (p 0) (q 0) (M - r * (K + 1)) =
      repeats (excursion p q K) r := by
    rw [e0]
    exact List.append_nil _
  rw [e1] at h1
  have h2 := tent_eq_sum_of_tiles L C hM h8 hK hB hε
  have e2 : tent p q K (M - (K + 1)) (turns (p K) (q K) 1) =
      excursion p q K ++ turns (p 0) (q 0) (M - (K + 1)) := by
    unfold tent excursion
    simp only [List.append_assoc]
  rw [e2] at h2
  obtain ⟨c, hc⟩ : ∃ c, c = arcCost Ψ M (p 0) (q 0) (excursion p q K) K := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Ψ (tileOne p q M 0) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ range K, (2 * Ψ (tileTwo p q m j) - Ψ (tileOne p q M j)) :=
    ⟨_, rfl⟩
  have hK0 : (0 : ℝ) < (K : ℝ) + 1 := by
    have h3 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith only [h3]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hMr : (M : ℝ) = r * ((K : ℝ) + 1) := by
    rw [← hr, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h3 : |c - (S - K * T) / M| ≤ 4 * (K : ℝ) ^ 2 * ε := by
    have e3 : ∑ j ∈ range K, (2 * Ψ (tileTwo p q m j) - Ψ (tileOne p q M j) -
        Ψ (tileOne p q M 0)) / M = (S - K * T) / M := by
      rw [← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← hS, ← hT]
    rw [e3] at h2
    rw [hc]
    exact h2
  have h4 : |(r : ℝ) * c - r * ((S - K * T) / M)| ≤ r * (4 * (K : ℝ) ^ 2 * ε) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left h3 hr0
  have h5 : |Ψ (repeats (excursion p q K) r) - T - r * c| ≤ r * ε := by
    rw [hT, hc]
    exact h1
  have e4 : (T + S) / ((K : ℝ) + 1) = T + r * ((S - K * T) / M) := by
    have hr1 : (r : ℝ) ≠ 0 := fun h0 ↦ hM0.ne' (by rw [hMr, h0, zero_mul])
    have e5 : (r : ℝ) * ((S - K * T) / M) = (S - K * T) / ((K : ℝ) + 1) := by
      rw [hMr, ← mul_div_assoc, mul_div_mul_left _ _ hr1]
    rw [e5, div_eq_iff hK0.ne', add_mul, div_mul_cancel₀ _ hK0.ne']
    ring
  rw [← hS, ← hT, e4]
  have h6 := abs_le.mp h4
  have h7 := abs_le.mp h5
  exact abs_le.mpr ⟨by linarith only [h6.1, h7.1], by linarith only [h6.2, h7.2]⟩

end Main

end

end Aperanton.TheValueOfAWordThroughManyCellsIsASumOverTilesOnOneAndTwoCells4D
