/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# The identity of Garland as a sum of squares, and the cone of a connection with any group

Page: `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`, Gate 4 (G4-c, G4-d), staked at
`9837918ba0` before this file existed.

Two theorems about every finite complex of dimension two that meets their hypotheses.

The first is the identity of Garland, with its gap. On each triangle `(a, b, c)` and each
antisymmetric function `φ` of the ordered pairs,
`(φ ab + φ bc + φ ca)² + φ ab² + φ bc² + φ ca² = (φ ab - φ ac)² + (φ bc - φ ba)² + (φ ca - φ cb)²`:
the three squares on the right are the squares of the differences of the restrictions of `φ` to
the links of the three vertices along the edge of the link that the triangle is. Summed over the
triangles this is an identity of sums of squares, with no sign in it, and a gap of every link
above one half is a gap of the coboundary.

The second is the cone. A function `A` of the ordered pairs with values in any group and
`A b a = (A a b)⁻¹` agrees with the pure gauge of `a ↦ A a v` on the pair `(a, b)` exactly when
its holonomy around `(a, b, v)` is trivial. Summed over the base `v`, the defects of the cones are
the excited triples: some pure gauge is within `excited / n` pairs of `A`. No hypothesis is made
on the group: it need not be abelian and its centre may be trivial.

## What this file proves
* Part 1. `TwoComplex`, `triSum`, `mult`, `linkEnergy`; `garland_identity`; `garland_gap` (a gap
  `λ` of every link gives `3 (2 λ - 1)` times the weighted square as a lower bound of the sum of
  the squares of the coboundary, for `φ` of weighted mean zero on every link);
  `garland_vanishing` (for `λ > 1 / 2`, such a `φ` with vanishing coboundary vanishes on every
  pair that lies in a triangle).
* Part 2. `hol`, `pureGauge`, `hol_pureGauge`, `cone_iff`, `coneDefect`, `excited`,
  `sum_coneDefect`, `exists_pureGauge_near` (`n ·` the distance to some pure gauge is at most the
  number of the excited ordered triples: in unordered terms, the distance is at most `3 / n` times
  the number of the excited triangles), `excited_ge` (the same as a lower bound of the number of
  the excited triples by the distance to the pure gauges).

## What it does not prove
The quotients of the building of `PGL₅` by a lattice are not constructed, and no gap of their
links is proved: `garland_gap` takes the gap of the links as a hypothesis. The second part is a
statement about the complete complex on a finite set, in which every triple is a triangle.
-/

set_option autoImplicit false

namespace Aperanton.GarlandCone

open Finset

/-! ## Part 1. The identity of Garland on a complex of dimension two -/

section Garland

variable {V : Type*}

/-- A complex of dimension two on the vertices `V`: its triangles, as a relation on the ordered
triples that does not change under the rotation and the reversal of a triple. -/
structure TwoComplex (V : Type*) where
  /-- The triangles. -/
  tri : V → V → V → Prop
  [dec : ∀ a b c, Decidable (tri a b c)]
  rot : ∀ a b c, tri a b c → tri b c a
  rev : ∀ a b c, tri a b c → tri a c b

attribute [instance] TwoComplex.dec

theorem tri_rot_iff (X : TwoComplex V) (a b c : V) : X.tri b c a ↔ X.tri a b c :=
  ⟨fun h => X.rot _ _ _ (X.rot _ _ _ h), X.rot a b c⟩

variable [Fintype V]

/-- A sum over the triangles, each counted once for each of its orderings. -/
def triSum (X : TwoComplex V) (F : V → V → V → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if X.tri a b c then F a b c else 0

/-- The number of the triangles on an ordered pair. -/
def mult (X : TwoComplex V) (a b : V) : ℝ := ∑ c, if X.tri a b c then 1 else 0

/-- The energy of a function on the link of a vertex: the squares of its differences along the
edges of the link (each edge of the link once for each of its two orderings). -/
def linkEnergy (X : TwoComplex V) (a : V) (g : V → ℝ) : ℝ :=
  ∑ b, ∑ c, if X.tri a b c then (g b - g c) ^ 2 else 0

/-- A sum over the triangles does not change under the rotation of the summand. -/
theorem triSum_rot (X : TwoComplex V) (F : V → V → V → ℝ) :
    triSum X (fun a b c => F b c a) = triSum X F := by
  unfold triSum
  calc ∑ a, ∑ b, ∑ c, (if X.tri a b c then F b c a else 0)
      = ∑ a, ∑ b, ∑ c, (if X.tri b c a then F b c a else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => if_congr (tri_rot_iff X a b c).symm rfl rfl
    _ = ∑ b, ∑ a, ∑ c, (if X.tri b c a then F b c a else 0) := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, (if X.tri b c a then F b c a else 0) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem triSum_add (X : TwoComplex V) (F H : V → V → V → ℝ) :
    triSum X (fun a b c => F a b c + H a b c) = triSum X F + triSum X H := by
  unfold triSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

theorem triSum_sub (X : TwoComplex V) (F H : V → V → V → ℝ) :
    triSum X (fun a b c => F a b c - H a b c) = triSum X F - triSum X H := by
  unfold triSum
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- The sum over the triangles of a function of the first two vertices. -/
theorem triSum_pair (X : TwoComplex V) (φ : V → V → ℝ) :
    triSum X (fun a b _ => φ a b) = ∑ a, ∑ b, mult X a b * φ a b := by
  unfold triSum mult
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- **THE IDENTITY OF GARLAND.** For an antisymmetric function `φ` of the ordered pairs: the sum
over the triangles of the square of the coboundary is three times the sum of the energies of the
restrictions of `φ` to the links of the vertices, minus three times the weighted square of `φ`. -/
theorem garland_identity (X : TwoComplex V) (φ : V → V → ℝ) (hφ : ∀ a b, φ b a = -φ a b) :
    triSum X (fun a b c => (φ a b + φ b c + φ c a) ^ 2) =
      3 * ∑ a, linkEnergy X a (φ a) - 3 * ∑ a, ∑ b, mult X a b * φ a b ^ 2 := by
  have hpoint : ∀ a b c, (φ a b + φ b c + φ c a) ^ 2 =
      ((φ a b - φ a c) ^ 2 + (φ b c - φ b a) ^ 2 + (φ c a - φ c b) ^ 2) -
        (φ a b ^ 2 + φ b c ^ 2 + φ c a ^ 2) := by
    intro a b c
    rw [hφ a b, hφ b c, hφ c a]
    ring
  have hL : triSum X (fun a b c => (φ a b - φ a c) ^ 2) = ∑ a, linkEnergy X a (φ a) := rfl
  have hLb : triSum X (fun a b c => (φ b c - φ b a) ^ 2) = ∑ a, linkEnergy X a (φ a) := by
    rw [← hL]
    exact triSum_rot X (fun a b c => (φ a b - φ a c) ^ 2)
  have hLc : triSum X (fun a b c => (φ c a - φ c b) ^ 2) = ∑ a, linkEnergy X a (φ a) := by
    rw [← hLb]
    exact triSum_rot X (fun a b c => (φ b c - φ b a) ^ 2)
  have hG : triSum X (fun a b _ => φ a b ^ 2) = ∑ a, ∑ b, mult X a b * φ a b ^ 2 :=
    triSum_pair X (fun a b => φ a b ^ 2)
  have hGb : triSum X (fun _ b c => φ b c ^ 2) = ∑ a, ∑ b, mult X a b * φ a b ^ 2 := by
    rw [← hG]
    exact triSum_rot X (fun a b _ => φ a b ^ 2)
  have hGc : triSum X (fun a _ c => φ c a ^ 2) = ∑ a, ∑ b, mult X a b * φ a b ^ 2 := by
    rw [← hGb]
    exact triSum_rot X (fun _ b c => φ b c ^ 2)
  simp_rw [hpoint]
  rw [triSum_sub, triSum_add, triSum_add, triSum_add, triSum_add, hL, hLb, hLc, hG, hGb, hGc]
  ring

/-- **THE GAP OF GARLAND.** If on the link of every vertex the energy of a function of weighted
mean zero is at least `2 λ` times its weighted square (the gap `λ` of the link, each of its edges
counted twice), then for an antisymmetric `φ` whose restriction to every link has weighted mean
zero, the sum over the triangles of the square of the coboundary is at least `3 (2 λ - 1)` times
the weighted square of `φ`. -/
theorem garland_gap (X : TwoComplex V) (lam : ℝ)
    (hgap : ∀ (a : V) (g : V → ℝ), ∑ b, mult X a b * g b = 0 →
      2 * lam * ∑ b, mult X a b * g b ^ 2 ≤ linkEnergy X a g)
    (φ : V → V → ℝ) (hφ : ∀ a b, φ b a = -φ a b) (hco : ∀ a, ∑ b, mult X a b * φ a b = 0) :
    3 * (2 * lam - 1) * ∑ a, ∑ b, mult X a b * φ a b ^ 2 ≤
      triSum X (fun a b c => (φ a b + φ b c + φ c a) ^ 2) := by
  rw [garland_identity X φ hφ]
  have h : 2 * lam * ∑ a, ∑ b, mult X a b * φ a b ^ 2 ≤ ∑ a, linkEnergy X a (φ a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hgap a (φ a) (hco a)
  nlinarith [h]

theorem mult_nonneg (X : TwoComplex V) (a b : V) : 0 ≤ mult X a b := by
  unfold mult
  refine Finset.sum_nonneg fun c _ => ?_
  split_ifs <;> norm_num

/-- **THE VANISHING OF GARLAND.** If the gap of every link is above one half, an antisymmetric
function of weighted mean zero on every link whose coboundary vanishes on every triangle vanishes
on every pair that lies in a triangle. -/
theorem garland_vanishing (X : TwoComplex V) {lam : ℝ} (hlam : 1 / 2 < lam)
    (hgap : ∀ (a : V) (g : V → ℝ), ∑ b, mult X a b * g b = 0 →
      2 * lam * ∑ b, mult X a b * g b ^ 2 ≤ linkEnergy X a g)
    (φ : V → V → ℝ) (hφ : ∀ a b, φ b a = -φ a b) (hco : ∀ a, ∑ b, mult X a b * φ a b = 0)
    (hclosed : ∀ a b c, X.tri a b c → φ a b + φ b c + φ c a = 0) (a b c : V)
    (habc : X.tri a b c) : φ a b = 0 := by
  have hzero : triSum X (fun a b c => (φ a b + φ b c + φ c a) ^ 2) = 0 := by
    unfold triSum
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => ?_
    by_cases h : X.tri a b c
    · simp only [h, ↓reduceIte, hclosed a b c h]
      norm_num
    · simp only [h, ↓reduceIte]
  have hg := garland_gap X lam hgap φ hφ hco
  rw [hzero] at hg
  have hnn : 0 ≤ ∑ a, ∑ b, mult X a b * φ a b ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mult_nonneg X a b) (sq_nonneg _)
  have hsum : ∑ a, ∑ b, mult X a b * φ a b ^ 2 = 0 := by
    have hpos : 0 < 3 * (2 * lam - 1) := by linarith
    nlinarith [hg, hnn, hpos]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mult_nonneg X a b) (sq_nonneg _))).mp hsum a (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
    mul_nonneg (mult_nonneg X a b) (sq_nonneg _))).mp h1 b (Finset.mem_univ b)
  have hm : 0 < mult X a b := by
    unfold mult
    refine Finset.sum_pos' (fun c _ => by split_ifs <;> norm_num) ⟨c, Finset.mem_univ c, ?_⟩
    simp only [habc, ↓reduceIte]
    norm_num
  have h3 : φ a b ^ 2 = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hm.ne'
    · exact h
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h3

end Garland

/-! ## Part 2. The cone: a connection with few excited triangles is near a pure gauge -/

section Cone

variable {V : Type*} [Fintype V] {G : Type*} [Group G] [DecidableEq G]

/-- The holonomy of a function of the ordered pairs around a triple. -/
def hol (A : V → V → G) (a b c : V) : G := A a b * A b c * A c a

/-- The pure gauge of a function of the vertices. -/
def pureGauge (g : V → G) : V → V → G := fun a b => g a * (g b)⁻¹

omit [Fintype V] [DecidableEq G] in
/-- A pure gauge has trivial holonomy around every triple. -/
theorem hol_pureGauge (g : V → G) (a b c : V) : hol (pureGauge g) a b c = 1 := by
  unfold hol pureGauge
  group

omit [Fintype V] [DecidableEq G] in
/-- **The cone.** For a function with `A b a = (A a b)⁻¹`: at the base `v`, the value on `(a, b)`
is the value of the pure gauge of `a ↦ A a v` exactly when the holonomy around `(a, b, v)` is
trivial. -/
theorem cone_iff (A : V → V → G) (hinv : ∀ a b, A b a = (A a b)⁻¹) (v a b : V) :
    A a b = pureGauge (fun x => A x v) a b ↔ hol A a b v = 1 := by
  unfold pureGauge hol
  rw [hinv a v]
  constructor
  · intro h
    rw [h]
    group
  · intro h
    have h' : A a b = (A b v * (A a v)⁻¹)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact h)
    rw [h']
    group

/-- The number of the ordered pairs on which a function differs from the pure gauge of the cone at
`v`. -/
def coneDefect (A : V → V → G) (v : V) : ℕ :=
  (Finset.univ.filter fun p : V × V => A p.1 p.2 ≠ pureGauge (fun x => A x v) p.1 p.2).card

/-- The number of the ordered triples of nontrivial holonomy. -/
def excited (A : V → V → G) : ℕ :=
  (Finset.univ.filter fun t : V × V × V => hol A t.1 t.2.1 t.2.2 ≠ 1).card

/-- **The defects of the cones add up to the excited triples.** -/
theorem sum_coneDefect (A : V → V → G) (hinv : ∀ a b, A b a = (A a b)⁻¹) :
    ∑ v, coneDefect A v = excited A := by
  unfold coneDefect excited
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
  have h := cone_iff A hinv v a b
  by_cases hh : hol A a b v = 1
  · simp only [h.mpr hh, hh, ne_eq, not_true_eq_false, ↓reduceIte]
  · have hne : ¬ (A a b = pureGauge (fun x => A x v) a b) := fun e => hh (h.mp e)
    simp only [hne, hh, ne_eq, not_false_eq_true, ↓reduceIte]

/-- **THE BARRIER, WITH NO HYPOTHESIS ON THE CENTRE.** For every group and every function of the
ordered pairs of a finite set with `A b a = (A a b)⁻¹`: there is a pure gauge from which `A`
differs on at most `excited / n` ordered pairs. In unordered terms: the distance to the pure gauges
is at most `3 / n` times the number of the excited triangles. -/
theorem exists_pureGauge_near (A : V → V → G) (hinv : ∀ a b, A b a = (A a b)⁻¹) :
    ∃ g : V → G, Fintype.card V *
      (Finset.univ.filter fun p : V × V => A p.1 p.2 ≠ pureGauge g p.1 p.2).card ≤ excited A := by
  by_cases hV : Nonempty V
  · by_contra hcon
    have hall : ∀ v : V, excited A < Fintype.card V * coneDefect A v :=
      fun v => not_le.mp fun hle => hcon ⟨fun x => A x v, hle⟩
    have hsum : ∑ _v : V, excited A < ∑ v : V, Fintype.card V * coneDefect A v :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => hall v
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum,
      sum_coneDefect A hinv] at hsum
    exact lt_irrefl _ hsum
  · have hcard : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV)
    exact ⟨fun _ => 1, by rw [hcard, zero_mul]; exact Nat.zero_le _⟩

/-- The same barrier read as a lower bound of the energy: the excited triples are at least `n`
times the least number of the ordered pairs on which `A` differs from a pure gauge. -/
theorem excited_ge (A : V → V → G) (hinv : ∀ a b, A b a = (A a b)⁻¹) (d : ℕ)
    (hd : ∀ g : V → G,
      d ≤ (Finset.univ.filter fun p : V × V => A p.1 p.2 ≠ pureGauge g p.1 p.2).card) :
    Fintype.card V * d ≤ excited A := by
  obtain ⟨g, hg⟩ := exists_pureGauge_near A hinv
  exact (Nat.mul_le_mul_left _ (hd g)).trans hg

end Cone

end Aperanton.GarlandCone
