/-
  Aperanton/UrsellSplitPair4D.lean -- THREE CHECKS ON THE FOURTH CUMULANT OF THE SPECIFICATION:
  A VANISHING FOURTH CUMULANT IS NOT WICK'S RULE; A NORMALISATION HOLDS ONE NUMBER; AND THE
  CUMULANTS OF A SPLIT PAIR ARE 48 PRODUCTS IN WHICH THE COVARIANCE INSIDE A PAIR DOES NOT OCCUR.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 28
  (staked before this module, commit 6226b29859); predictions N1, N2, N3.

  N1.  `lawMoment_table`: the law with the masses 1/3, 1/2, 1/6 at −1, 0, 2 has the moments
       1, 0, 1, 1, 3.  `ursellPoly4_lawTable`: the table of four equal copies of it has fourth
       Ursell cumulant 0.  `lawTable_not_wick`: no means and covariances give its third moment by
       Wick's rule.
  N2.  `ursellPoly4_smul`: `ursellPoly4` is homogeneous of degree four.  `ursell_ratio_smul`: the
       ratio of the cumulant to the square of a variance is the same for every normalisation.
       `ursellPoly4_tail_ne_zero`, `ursellPoly4_tail_tendsto`: tables of variance 1 whose cumulant
       is not zero at any index and tends to zero.
  N3.  `wick`: Wick's rule on a list of points, the first point paired with each later one.
       `pairMoment`: the moments of the pair fields `φ(p.1) φ(p.2) − g p.1 p.2`.
       `pairMoment_one`, `pairMoment_two`, `pairMoment_three`: 0, two products, eight products.
       `pairUrsell_eq_cycles`: the fourth Ursell cumulant of four pair fields is the sum of the 48
       products of the three cyclic orders.  `pairUrsell_squares`: at coinciding ends it is
       `16 (g₀₁g₁₂g₂₃g₀₃ + g₀₁g₁₃g₂₃g₀₂ + g₀₂g₁₂g₁₃g₀₃)`.  `pairUrsell_ne_zero`: for a positive
       covariance it is not zero.

  WHAT THIS IS NOT.  A statement about `schwinger`.  The moments here are Wick's rule on a list;
  that a limit of lattice fields has such moments is nowhere proved, and a vanishing fourth cumulant
  does not give it (N1).  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClayMillenniumSpec4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.UrsellSplitPair

open Filter Topology
open Aperanton.ClayMillenniumSpec4D

noncomputable section

/-! ## N1. A vanishing fourth cumulant is not Wick's rule -/

/-- The moments of the law that puts the masses 1/3, 1/2, 1/6 at the points −1, 0, 2. -/
def lawMoment (k : ℕ) : ℚ := 1 / 3 * (-1) ^ k + 1 / 2 * 0 ^ k + 1 / 6 * 2 ^ k

/-- Total mass 1, mean 0, and second, third and fourth moments 1, 1, 3. -/
theorem lawMoment_table :
    lawMoment 0 = 1 ∧ lawMoment 1 = 0 ∧ lawMoment 2 = 1 ∧ lawMoment 3 = 1 ∧ lawMoment 4 = 3 := by
  unfold lawMoment
  norm_num

/-- **THE FOURTH URSELL CUMULANT OF FOUR EQUAL COPIES OF THE LAW IS ZERO.** -/
theorem ursellPoly4_lawTable : ursellPoly4 0 0 0 0 1 1 1 1 1 1 1 1 1 1 3 = 0 := by
  unfold ursellPoly4
  norm_num

/-- **AND THE TABLE IS NOT WICK'S**: at means zero Wick's rule gives the third moment zero, and
the table has one. -/
theorem lawTable_not_wick :
    ¬ ∃ m0 m1 m2 c01 c02 c12 : ℂ, m0 = 0 ∧ m1 = 0 ∧ m2 = 0 ∧
      m0 * m1 * m2 + m0 * c12 + m1 * c02 + m2 * c01 = 1 := by
  rintro ⟨m0, m1, m2, c01, c02, c12, rfl, rfl, rfl, h⟩
  norm_num at h

/-! ## N2. A normalisation holds one number -/

/-- **`ursellPoly4` IS HOMOGENEOUS OF DEGREE FOUR.** -/
theorem ursellPoly4_smul
    (c m0 m1 m2 m3 m01 m02 m03 m12 m13 m23 m012 m013 m023 m123 m0123 : ℂ) :
    ursellPoly4 (c * m0) (c * m1) (c * m2) (c * m3)
      (c ^ 2 * m01) (c ^ 2 * m02) (c ^ 2 * m03) (c ^ 2 * m12) (c ^ 2 * m13) (c ^ 2 * m23)
      (c ^ 3 * m012) (c ^ 3 * m013) (c ^ 3 * m023) (c ^ 3 * m123) (c ^ 4 * m0123) =
    c ^ 4 * ursellPoly4 m0 m1 m2 m3 m01 m02 m03 m12 m13 m23 m012 m013 m023 m123 m0123 := by
  unfold ursellPoly4
  ring

/-- **THE RATIO OF THE CUMULANT TO THE SQUARE OF A VARIANCE DOES NOT DEPEND ON THE
NORMALISATION.** -/
theorem ursell_ratio_smul {c : ℂ} (hc : c ≠ 0)
    (m0 m1 m2 m3 m01 m02 m03 m12 m13 m23 m012 m013 m023 m123 m0123 v : ℂ) :
    ursellPoly4 (c * m0) (c * m1) (c * m2) (c * m3)
        (c ^ 2 * m01) (c ^ 2 * m02) (c ^ 2 * m03) (c ^ 2 * m12) (c ^ 2 * m13) (c ^ 2 * m23)
        (c ^ 3 * m012) (c ^ 3 * m013) (c ^ 3 * m023) (c ^ 3 * m123) (c ^ 4 * m0123) /
      (c ^ 2 * v) ^ 2 =
    ursellPoly4 m0 m1 m2 m3 m01 m02 m03 m12 m13 m23 m012 m013 m023 m123 m0123 / v ^ 2 := by
  rw [ursellPoly4_smul]
  have e : (c ^ 2 * v) ^ 2 = c ^ 4 * v ^ 2 := by ring
  rw [e, mul_div_mul_left _ _ (pow_ne_zero 4 hc)]

/-- Tables of means zero and covariances one whose cumulant is `1/(k+1)`. -/
theorem ursellPoly4_tail (k : ℕ) :
    ursellPoly4 0 0 0 0 1 1 1 1 1 1 0 0 0 0 (3 + 1 / ((k : ℂ) + 1)) = 1 / ((k : ℂ) + 1) := by
  unfold ursellPoly4
  ring

/-- The cumulant is not zero at any index. -/
theorem ursellPoly4_tail_ne_zero (k : ℕ) :
    ursellPoly4 0 0 0 0 1 1 1 1 1 1 0 0 0 0 (3 + 1 / ((k : ℂ) + 1)) ≠ 0 := by
  rw [ursellPoly4_tail]
  have h : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  exact one_div_ne_zero h

/-- **NOT ZERO AT ANY INDEX, AND THE LIMIT IS ZERO.** -/
theorem ursellPoly4_tail_tendsto :
    Tendsto (fun k : ℕ ↦ ursellPoly4 0 0 0 0 1 1 1 1 1 1 0 0 0 0 (3 + 1 / ((k : ℂ) + 1)))
      atTop (𝓝 0) := by
  simp only [ursellPoly4_tail]
  have h : Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h

/-! ## N3. Wick's rule on a list, and the pair fields -/

section Wick

variable {R : Type*} [CommRing R] {α : Type*}

/-- Every way to take one member out of a list, with the others kept in their order. -/
def picks : List α → List (α × List α)
  | [] => []
  | a :: l => (a, l) :: (picks l).map fun p ↦ (p.1, a :: p.2)

/-- **WICK'S RULE** on a list of points, with covariance `g` and means zero: the first point is
paired with each later one.  The first argument is fuel. -/
def wick (g : α → α → R) : ℕ → List α → R
  | 0, _ => 1
  | _ + 1, [] => 1
  | n + 1, a :: l => ((picks l).map fun p ↦ g a p.1 * wick g n p.2).sum

/-- Wick's rule with the length of the list as fuel. -/
def wickOf (g : α → α → R) (l : List α) : R := wick g l.length l

/-- The moment of a product of the pair fields `φ(p.1) φ(p.2) − g p.1 p.2`, the points already
taken being `pts`: every pair gives its two points, or minus its covariance. -/
def pairMoment (g : α → α → R) : List (α × α) → List α → R
  | [], pts => wickOf g pts
  | p :: l, pts => pairMoment g l (pts ++ [p.1, p.2]) - g p.1 p.2 * pairMoment g l pts

/-- An end of a pair. -/
def pend (p : α × α) (s : Bool) : α := bif s then p.1 else p.2

/-- The cyclic order `0 → 1 → 2 → 3 → 0` of four pairs: at every pair the cycle leaves by the end
`s` and enters by the other. -/
def cycA (g : α → α → R) (p0 p1 p2 p3 : α × α) : R :=
  ∑ s0 : Bool, ∑ s1 : Bool, ∑ s2 : Bool, ∑ s3 : Bool,
    g (pend p0 s0) (pend p1 !s1) * g (pend p1 s1) (pend p2 !s2) *
      g (pend p2 s2) (pend p3 !s3) * g (pend p0 !s0) (pend p3 s3)

/-- The cyclic order `0 → 1 → 3 → 2 → 0`. -/
def cycB (g : α → α → R) (p0 p1 p2 p3 : α × α) : R :=
  ∑ s0 : Bool, ∑ s1 : Bool, ∑ s2 : Bool, ∑ s3 : Bool,
    g (pend p0 s0) (pend p1 !s1) * g (pend p1 s1) (pend p3 !s3) *
      g (pend p2 !s2) (pend p3 s3) * g (pend p0 !s0) (pend p2 s2)

/-- The cyclic order `0 → 2 → 1 → 3 → 0`. -/
def cycC (g : α → α → R) (p0 p1 p2 p3 : α × α) : R :=
  ∑ s0 : Bool, ∑ s1 : Bool, ∑ s2 : Bool, ∑ s3 : Bool,
    g (pend p0 s0) (pend p2 !s2) * g (pend p1 !s1) (pend p2 s2) *
      g (pend p1 s1) (pend p3 !s3) * g (pend p0 !s0) (pend p3 s3)

/-- A pair field has mean zero. -/
theorem pairMoment_one (g : α → α → R) (p : α × α) : pairMoment g [p] [] = 0 := by
  simp only [pairMoment, wickOf, wick, picks, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, List.nil_append, List.cons_append]
  ring

/-- **THE SECOND MOMENT OF TWO PAIR FIELDS**: the two matchings that join the pairs. -/
theorem pairMoment_two (g : α → α → R) (p q : α × α) :
    pairMoment g [p, q] [] = g p.1 q.1 * g p.2 q.2 + g p.1 q.2 * g p.2 q.1 := by
  simp only [pairMoment, wickOf, wick, picks, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, List.nil_append, List.cons_append]
  ring

/-- **THE THIRD MOMENT OF THREE PAIR FIELDS**: the eight matchings of the one cyclic order. -/
theorem pairMoment_three (g : α → α → R) (p0 p1 p2 : α × α) :
    pairMoment g [p0, p1, p2] [] =
      ∑ s0 : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
        g (pend p0 s0) (pend p1 !s1) * g (pend p1 s1) (pend p2 !s2) *
          g (pend p0 !s0) (pend p2 s2) := by
  simp only [pairMoment, wickOf, wick, picks, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    pend, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false]
  ring

end Wick

/-- The fourth Ursell cumulant of the table of four pair fields, on the polynomial of the
specification. -/
def pairUrsell {α : Type*} (g : α → α → ℂ) (p0 p1 p2 p3 : α × α) : ℂ :=
  ursellPoly4 (pairMoment g [p0] []) (pairMoment g [p1] []) (pairMoment g [p2] [])
    (pairMoment g [p3] [])
    (pairMoment g [p0, p1] []) (pairMoment g [p0, p2] []) (pairMoment g [p0, p3] [])
    (pairMoment g [p1, p2] []) (pairMoment g [p1, p3] []) (pairMoment g [p2, p3] [])
    (pairMoment g [p0, p1, p2] []) (pairMoment g [p0, p1, p3] []) (pairMoment g [p0, p2, p3] [])
    (pairMoment g [p1, p2, p3] []) (pairMoment g [p0, p1, p2, p3] [])

/-- **THE FOURTH URSELL CUMULANT OF FOUR PAIR FIELDS IS THE SUM OVER THE THREE CYCLIC ORDERS**: 48
products, and the covariance inside a pair does not occur in it. -/
theorem pairUrsell_eq_cycles {α : Type*} (g : α → α → ℂ) (p0 p1 p2 p3 : α × α) :
    pairUrsell g p0 p1 p2 p3 =
      cycA g p0 p1 p2 p3 + cycB g p0 p1 p2 p3 + cycC g p0 p1 p2 p3 := by
  simp only [pairUrsell, ursellPoly4, cycA, cycB, cycC, pairMoment, wickOf, wick, picks,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    List.nil_append, List.cons_append, pend, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
    Bool.not_true, Bool.not_false]
  ring

/-- **AT COINCIDING ENDS**: the cumulant of four squares is sixteen times the three cycles, and
the variance at a point does not occur. -/
theorem pairUrsell_squares {α : Type*} (g : α → α → ℂ) (x0 x1 x2 x3 : α) :
    pairUrsell g (x0, x0) (x1, x1) (x2, x2) (x3, x3) =
      16 * (g x0 x1 * g x1 x2 * g x2 x3 * g x0 x3 + g x0 x1 * g x1 x3 * g x2 x3 * g x0 x2 +
        g x0 x2 * g x1 x2 * g x1 x3 * g x0 x3) := by
  rw [pairUrsell_eq_cycles]
  simp only [cycA, cycB, cycC, pend, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Bool.not_true,
    Bool.not_false]
  ring

/-- The second moment of two squares is twice the square of the covariance. -/
theorem pairMoment_two_squares {R : Type*} [CommRing R] {α : Type*} (g : α → α → R) (x y : α) :
    pairMoment g [(x, x), (y, y)] [] = 2 * g x y ^ 2 := by
  rw [pairMoment_two]
  ring

/-- The third moment of three squares is eight times the triangle. -/
theorem pairMoment_three_squares {R : Type*} [CommRing R] {α : Type*} (g : α → α → R)
    (x0 x1 x2 : α) :
    pairMoment g [(x0, x0), (x1, x1), (x2, x2)] [] = 8 * (g x0 x1 * g x1 x2 * g x0 x2) := by
  rw [pairMoment_three]
  simp only [pend, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Bool.not_true,
    Bool.not_false]
  ring

/-- **THE FOURTH MOMENT OF FOUR SQUARES, FROM WICK'S RULE**: four times the three products of two
squared covariances, and sixteen times the three cycles.  With `pairMoment_two_squares` and
`pairMoment_three_squares` this is the table of the Wick square. -/
theorem pairMoment_four_squares {R : Type*} [CommRing R] {α : Type*} (g : α → α → R)
    (x0 x1 x2 x3 : α) :
    pairMoment g [(x0, x0), (x1, x1), (x2, x2), (x3, x3)] [] =
      4 * (g x0 x1 ^ 2 * g x2 x3 ^ 2 + g x0 x2 ^ 2 * g x1 x3 ^ 2 + g x0 x3 ^ 2 * g x1 x2 ^ 2) +
      16 * (g x0 x1 * g x1 x2 * g x2 x3 * g x0 x3 + g x0 x1 * g x1 x3 * g x2 x3 * g x0 x2 +
        g x0 x2 * g x1 x2 * g x1 x3 * g x0 x3) := by
  simp only [pairMoment, wickOf, wick, picks, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, List.nil_append, List.cons_append]
  ring

/-- **THE TABLE OF THE DERANGEMENTS, ON THE POLYNOMIAL**: the table with second moments `g²`, third
moments `2 g g g` and fourth moment the three products of squares plus twice the three cycles has
fourth Ursell cumulant twice the three cycles.  Its second moments are half, and its cumulant an
eighth, of those of the table of the square (`pairMoment_two_squares`, `pairUrsell_squares`).  The
table is typed here; that it is the composite of a complex field is not derived in this module. -/
theorem complexPair_table (g01 g02 g03 g12 g13 g23 : ℂ) :
    ursellPoly4 0 0 0 0 (g01 ^ 2) (g02 ^ 2) (g03 ^ 2) (g12 ^ 2) (g13 ^ 2) (g23 ^ 2)
      (2 * (g01 * g12 * g02)) (2 * (g01 * g13 * g03)) (2 * (g02 * g23 * g03))
      (2 * (g12 * g23 * g13))
      ((g01 ^ 2 * g23 ^ 2 + g02 ^ 2 * g13 ^ 2 + g03 ^ 2 * g12 ^ 2) +
        2 * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03)) =
      2 * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03) := by
  unfold ursellPoly4
  ring

/-- For a positive covariance the three cycles are positive. -/
theorem cycles_pos {α : Type*} (g : α → α → ℝ) (hg : ∀ x y : α, 0 < g x y)
    (p0 p1 p2 p3 : α × α) :
    0 < cycA g p0 p1 p2 p3 + cycB g p0 p1 p2 p3 + cycC g p0 p1 p2 p3 := by
  have hA : 0 < cycA g p0 p1 p2 p3 := by
    unfold cycA
    refine Finset.sum_pos (fun s0 _ ↦ Finset.sum_pos (fun s1 _ ↦ Finset.sum_pos (fun s2 _ ↦
      Finset.sum_pos (fun s3 _ ↦ ?_) Finset.univ_nonempty) Finset.univ_nonempty)
      Finset.univ_nonempty) Finset.univ_nonempty
    exact mul_pos (mul_pos (mul_pos (hg _ _) (hg _ _)) (hg _ _)) (hg _ _)
  have hB : 0 < cycB g p0 p1 p2 p3 := by
    unfold cycB
    refine Finset.sum_pos (fun s0 _ ↦ Finset.sum_pos (fun s1 _ ↦ Finset.sum_pos (fun s2 _ ↦
      Finset.sum_pos (fun s3 _ ↦ ?_) Finset.univ_nonempty) Finset.univ_nonempty)
      Finset.univ_nonempty) Finset.univ_nonempty
    exact mul_pos (mul_pos (mul_pos (hg _ _) (hg _ _)) (hg _ _)) (hg _ _)
  have hC : 0 < cycC g p0 p1 p2 p3 := by
    unfold cycC
    refine Finset.sum_pos (fun s0 _ ↦ Finset.sum_pos (fun s1 _ ↦ Finset.sum_pos (fun s2 _ ↦
      Finset.sum_pos (fun s3 _ ↦ ?_) Finset.univ_nonempty) Finset.univ_nonempty)
      Finset.univ_nonempty) Finset.univ_nonempty
    exact mul_pos (mul_pos (mul_pos (hg _ _) (hg _ _)) (hg _ _)) (hg _ _)
  linarith

/-- **FOR A POSITIVE COVARIANCE THE FOURTH URSELL CUMULANT OF FOUR PAIR FIELDS IS NOT ZERO.** -/
theorem pairUrsell_ne_zero {α : Type*} (g : α → α → ℝ) (hg : ∀ x y : α, 0 < g x y)
    (p0 p1 p2 p3 : α × α) :
    pairUrsell (fun x y ↦ (g x y : ℂ)) p0 p1 p2 p3 ≠ 0 := by
  rw [pairUrsell_eq_cycles]
  have hcast : cycA (fun x y ↦ (g x y : ℂ)) p0 p1 p2 p3 + cycB (fun x y ↦ (g x y : ℂ)) p0 p1 p2 p3 +
      cycC (fun x y ↦ (g x y : ℂ)) p0 p1 p2 p3 =
      ((cycA g p0 p1 p2 p3 + cycB g p0 p1 p2 p3 + cycC g p0 p1 p2 p3 : ℝ) : ℂ) := by
    simp only [cycA, cycB, cycC]
    push_cast
    rfl
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr (cycles_pos g hg p0 p1 p2 p3).ne'

end

end Aperanton.UrsellSplitPair

#print axioms Aperanton.UrsellSplitPair.lawMoment_table
#print axioms Aperanton.UrsellSplitPair.ursellPoly4_lawTable
#print axioms Aperanton.UrsellSplitPair.lawTable_not_wick
#print axioms Aperanton.UrsellSplitPair.ursellPoly4_smul
#print axioms Aperanton.UrsellSplitPair.ursell_ratio_smul
#print axioms Aperanton.UrsellSplitPair.ursellPoly4_tail_ne_zero
#print axioms Aperanton.UrsellSplitPair.ursellPoly4_tail_tendsto
#print axioms Aperanton.UrsellSplitPair.pairMoment_one
#print axioms Aperanton.UrsellSplitPair.pairMoment_two
#print axioms Aperanton.UrsellSplitPair.pairMoment_three
#print axioms Aperanton.UrsellSplitPair.pairUrsell_eq_cycles
#print axioms Aperanton.UrsellSplitPair.pairUrsell_squares
#print axioms Aperanton.UrsellSplitPair.pairMoment_two_squares
#print axioms Aperanton.UrsellSplitPair.cycles_pos
#print axioms Aperanton.UrsellSplitPair.pairUrsell_ne_zero
#print axioms Aperanton.UrsellSplitPair.pairMoment_three_squares
#print axioms Aperanton.UrsellSplitPair.pairMoment_four_squares
#print axioms Aperanton.UrsellSplitPair.complexPair_table
