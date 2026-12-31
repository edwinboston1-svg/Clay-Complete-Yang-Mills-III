/-
  Aperanton/Vacuity.lean -- THE VACUITY THEOREM FOR SMALL DOMAINS, ABOVE THE BARE KERNEL
  (THE ROAD'S PLAN R25.4; THE CROSSING CAMPAIGN §33 ADDENDUM NOTES 11, 17;
  from STDLIB/build/aperanton/ladder/Vacuity.lean under namespace Vacuity).
  No import, no axiom, no placeholder; omega, simp and decide the proof terms.

  A localization domain is a wall-connected finite family of unit cubes (Comm. Math. Phys. 109,
  p. 257), indexed by their lower corners in ℤ⁴. Any such family of n cubes admits an ordering
  in which every cube after the first shares a wall with an earlier one (breadth-first from any
  cube). Along such an ordering the family's extent in every coordinate grows by at most one cell
  per cube, so n cubes span at most n cells: for any two cubes p, q of the family,
  q_k − p_k ≤ n − 1 in every coordinate k (span_a .. span_d, one proof for every coordinate
  projection).
  The one-layer enlargement then spans at most n + 2 cells; a closed interval of length s ≤ L
  meets with positive measure at most two consecutive cells of length L, those two share a wall,
  and the big cubes met are a product of such pairs, all containing the common corner: the coarse
  hull's linear size is zero and the inequality 2 d_k(Z) ≥ L d_{k+1}(Z′) holds trivially for
  n + 2 ≤ L — for n ≤ 9 at L = 11 (and up to n ≤ L − 1 = 10). The enumeration at the end
  instantiates the interval clause at L = 11 for every extent e ≤ 9 (n ≤ 10) and every placement,
  by decide, and shows it sharp at n = 11 (e = 10).
-/

namespace Vacuity

structure Pt where
  a : Int
  b : Int
  c : Int
  d : Int

/-- two cubes share a wall: the indices differ by one in exactly one coordinate -/
def adj (p q : Pt) : Prop :=
  ((q.a = p.a + 1 ∨ q.a = p.a - 1) ∧ q.b = p.b ∧ q.c = p.c ∧ q.d = p.d) ∨
  (q.a = p.a ∧ (q.b = p.b + 1 ∨ q.b = p.b - 1) ∧ q.c = p.c ∧ q.d = p.d) ∨
  (q.a = p.a ∧ q.b = p.b ∧ (q.c = p.c + 1 ∨ q.c = p.c - 1) ∧ q.d = p.d) ∨
  (q.a = p.a ∧ q.b = p.b ∧ q.c = p.c ∧ (q.d = p.d + 1 ∨ q.d = p.d - 1))

/-- a wall-connected ordering: every cube after the first shares a wall with an earlier one -/
inductive Conn : List Pt → Prop
  | one (p : Pt) : Conn [p]
  | cons (q : Pt) (l : List Pt) (h : Conn l) (p : Pt) (hp : p ∈ l) (ha : adj p q) : Conn (q :: l)

theorem adj_a (p q : Pt) (h : adj p q) : q.a - p.a ≤ 1 ∧ p.a - q.a ≤ 1 := by
  unfold adj at h
  rcases h with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> omega
theorem adj_b (p q : Pt) (h : adj p q) : q.b - p.b ≤ 1 ∧ p.b - q.b ≤ 1 := by
  unfold adj at h
  rcases h with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ <;> omega
theorem adj_c (p q : Pt) (h : adj p q) : q.c - p.c ≤ 1 ∧ p.c - q.c ≤ 1 := by
  unfold adj at h
  rcases h with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
theorem adj_d (p q : Pt) (h : adj p q) : q.d - p.d ≤ 1 ∧ p.d - q.d ≤ 1 := by
  unfold adj at h
  rcases h with ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ <;> omega

/-- THE SPAN LEMMA for any coordinate projection f whose value moves by at most one across a wall:
    in a wall-connected family of n cubes any two values differ by at most n − 1 -/
theorem span_gen (f : Pt → Int) (hf : ∀ p q, adj p q → f q - f p ≤ 1 ∧ f p - f q ≤ 1)
    (l : List Pt) (h : Conn l) : ∀ x ∈ l, ∀ y ∈ l, f y - f x ≤ (l.length : Int) - 1 := by
  induction h with
  | one p =>
    intro x hx y hy
    simp only [List.mem_singleton] at hx hy
    subst hx; subst hy; simp
  | cons q l h p hp ha ih =>
    intro x hx y hy
    have hq := hf p q ha
    simp only [List.length_cons]
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · omega
    · have h1 := ih p hp y hy; omega
    · have h1 := ih x hx p hp; omega
    · have h1 := ih x hx y hy; omega

theorem span_a (l : List Pt) (h : Conn l) :
    ∀ x ∈ l, ∀ y ∈ l, y.a - x.a ≤ (l.length : Int) - 1 :=
  span_gen Pt.a adj_a l h
theorem span_b (l : List Pt) (h : Conn l) :
    ∀ x ∈ l, ∀ y ∈ l, y.b - x.b ≤ (l.length : Int) - 1 :=
  span_gen Pt.b adj_b l h
theorem span_c (l : List Pt) (h : Conn l) :
    ∀ x ∈ l, ∀ y ∈ l, y.c - x.c ≤ (l.length : Int) - 1 :=
  span_gen Pt.c adj_c l h
theorem span_d (l : List Pt) (h : Conn l) :
    ∀ x ∈ l, ∀ y ∈ l, y.d - x.d ≤ (l.length : Int) - 1 :=
  span_gen Pt.d adj_d l h

/-- THE INTERVAL CLAUSE: a family spanning lo .. hi (hi − lo ≤ n − 1) has enlargement
    [lo − 1, hi + 2]; a big cube of index i (cell [L i, L i + L]) meets it with positive
    measure iff L i < hi + 2 and L i + L > lo − 1 -/
def meetsL (L lo hi i : Int) : Bool := decide (L * i < hi + 2) && decide (L * i + L > lo - 1)

/-- no three consecutive indices meet: no i with cubes i − 1 and i + 1 both meeting -/
def twoAtMost (L lo hi : Int) : Bool :=
  [-2, -1, 0, 1, 2].all (fun i => !(meetsL L lo hi (i - 1) && meetsL L lo hi (i + 1)))

/-- at L = 11, for every extent e = hi − lo ≤ 9 (n ≤ 10 cubes) and every placement lo ∈ 0 .. 10,
    the big cubes met are at most two and consecutive, so the coarse hull's size is zero -/
theorem vacuity_at_L11 :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].all (fun lo =>
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].all (fun e => twoAtMost 11 lo (lo + e)))) = true := by decide

/-- the clause is sharp: at n = 11 = L (e = 10) the placement lo = 0 meets three consecutive big cubes -/
theorem vacuity_sharp_at_L11 : twoAtMost 11 0 10 = false := by decide

#print axioms adj_a
#print axioms adj_b
#print axioms adj_c
#print axioms adj_d
#print axioms span_gen
#print axioms span_a
#print axioms span_b
#print axioms span_c
#print axioms span_d
#print axioms vacuity_at_L11
#print axioms vacuity_sharp_at_L11

end Vacuity
