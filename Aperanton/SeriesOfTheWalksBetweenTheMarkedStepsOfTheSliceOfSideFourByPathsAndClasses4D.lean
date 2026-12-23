/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NumbersOfTheWalksBetweenTwoStepsOfTheTorusOfSideFourByClass4D
import Aperanton.ClosingTermsOfTheWalksWithMarkedLinksByTheSeriesOfThePlainWalks4D

/-!
# The series of the walks between the marked steps of the slice of side four, by paths and
classes

Namespace `Aperanton.SeriesBetweenTheMarkedSteps4D`.

The numbers of the phases of the marked links are read from tables above the series `corrSer`
of the walks between the steps along the special links. Here the tables are computed, on the
slice of side four at `b / 2 = 3267 / 20000`, from a description of the special links by lists
of moves from one site: the class of two steps (the module of the numbers of the walks by
class) is a function of the moves, and the series of a class to the length fifty is bounded by
a rational number that the kernel of Lean checks against the table of the numbers.

* `disp_opp`, `walkTo_eq_add`, `walkTo_append`, `walkTo_snoc`, `walkTo_map_opp`, `walkTo_sub`:
  the site reached by a list of moves; the difference of two such sites is the site reached
  from the origin by the first list and the opposite moves of the second.
* `rcI`, `rcZero`, `site_eq_zero_iff`, `walkTo_eq_iff`: two lists of moves from one site reach
  the same site if and only if the three coordinates of the joined list vanish.
* `nbCount_paths`, `folB`, `followsW_paths`, `rcZero_of_stepDst`: the numbers of the walks
  between two steps given by lists of moves and a move each, whether one may follow the other,
  and where a step ends.
* `sPath`, `sMove`, `step_eq_of_desc`, `clsD`, `nbCount_desc`, `folD`, `followsW_desc`, `arrD`,
  `arrD_of_stepDst`: the same for the steps along special links described by the list of moves
  to the first site of one of the two steps along each link and the move of that step.
* `hsum`, `headN`, `head_cast`, `S1N`, `S0N`, `headN_bounds`, `S1Q`, `S0Q`, `S1_le`, `S0_ge`:
  THE NUMBERS OF THE CLASSES. For every class `c`,
  `∑_{m < 50} x^(m+1) T_c(m+1) ≤ S1Q c` and `S0Q c ≤ ∑_{m < 50} x^(m+1) T_c(m)`,
  `x = 3267 / 20000`, with `S1Q`, `S0Q` in units `1e-9`; the kernel evaluates the 84 sums.
* `tailQ`, `tail_le`: the tail of a series past the length fifty is at most `18 / 100000`.
* `rhoQ`, `corrSer_le_rhoQ`: THE STATEMENT. For special links described from one site and no
  dead link, with `x = 3267 / 20000`:
  `x · corrSer x N (sp t', d') (sp t, d) n + [(sp t', d') may follow (sp t, d)] ≤ rhoQ t' d' t d`
  at every depth `n`, where
  `rhoQ = [may follow] + S1Q (class) − ∑ over the steps y along special links that (sp t', d')
  may follow of S0Q (class of y and (sp t, d)) + tailQ`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `S1Q 6 = 0.049890127` (a step and itself),
`S1Q 1 = 0.037616750` (a step and its reversal), `S0Q 14 = 0.009978025`; for the link `g` and a
link `i` at its far end, the series of the walks from the step back along `g` to that step is
at most `0.049890 − 0.009978 + 0.00018 = 0.040092`: the walks whose last step is along `i` are
taken out.

THE CONTROLS: with no step along a special link that `(sp t', d')` may follow the bound is the
plain series of the class plus the tail; `S0N` is a floor and `S1N` a ceiling: the kernel
refuses the table if one entry of `S1N` is lowered by one or one entry of `S0N` raised by one
(at the classes that occur).

THE FIELD IT WORKS TOWARDS: the hypothesis `hS` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278): the tables `rho`, `rcl` of the
two strands of the spin one.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

namespace Aperanton.SeriesBetweenTheMarkedSteps4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.WeightsByTheNumbersOfWalks4D (nbCount)
open Aperanton.ClosingTermsWithMarkedLinks4D
open Aperanton.NumbersOfTheWalksByClass4D

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. Sites by lists of moves -/

/-- The displacement of the opposite move. -/
theorem disp_opp (m : Move) : (disp (opp m) : Site3D M4) = -disp m := by
  rcases m with ⟨a, b⟩
  cases b
  · rfl
  · exact (neg_neg (disp ((a, false) : Move) : Site3D M4)).symm

theorem walkTo_cons (x : Site3D M4) (m : Move) (ms : List Move) :
    walkTo x (m :: ms) = walkTo (x + disp m) ms := rfl

/-- The site reached from a site is the site plus the site reached from the origin. -/
theorem walkTo_eq_add (ms : List Move) : ∀ x : Site3D M4, walkTo x ms = x + walkTo 0 ms := by
  induction ms with
  | nil =>
    intro x
    exact (add_zero x).symm
  | cons m ms ih =>
    intro x
    rw [walkTo_cons, walkTo_cons, ih (x + disp m), ih (0 + disp m)]
    abel

theorem walkTo_append (x : Site3D M4) (ms ms' : List Move) :
    walkTo x (ms ++ ms') = walkTo (walkTo x ms) ms' := by
  unfold walkTo
  rw [List.foldl_append]

theorem walkTo_snoc (x : Site3D M4) (ms : List Move) (m : Move) :
    walkTo x (ms ++ [m]) = walkTo x ms + disp m := by
  rw [walkTo_append]
  rfl

theorem walkTo_map_opp (ms : List Move) :
    walkTo (0 : Site3D M4) (ms.map opp) = -walkTo 0 ms := by
  induction ms with
  | nil => exact neg_zero.symm
  | cons m ms ih =>
    rw [List.map_cons, walkTo_cons, walkTo_cons, walkTo_eq_add (ms.map opp),
      walkTo_eq_add ms (0 + disp m), ih, disp_opp]
    abel

/-- **The difference of two sites reached from one site.** -/
theorem walkTo_sub (a : Site3D M4) (p1 p2 : List Move) :
    walkTo a p1 - walkTo a p2 = walkTo 0 (p1 ++ p2.map opp) := by
  rw [walkTo_append, walkTo_eq_add (p2.map opp) (walkTo 0 p1), walkTo_map_opp,
    walkTo_eq_add p1 a, walkTo_eq_add p2 a]
  abel

/-- A coordinate of the site reached from the origin by a list of moves. -/
def rcI (i : ℕ) (ms : List Move) : ℕ := ms.foldl (fun c m ↦ mv i (code m) c) 0

theorem coord_walkTo_zero0 (ms : List Move) :
    coord (walkTo (0 : Site3D M4) ms) 0 = rcI 0 ms := by
  rw [coord_walkTo, coord_zero]
  rfl

theorem coord_walkTo_zero1 (ms : List Move) :
    coord (walkTo (0 : Site3D M4) ms) 1 = rcI 1 ms := by
  rw [coord_walkTo, coord_zero]
  rfl

theorem coord_walkTo_zero2 (ms : List Move) :
    coord (walkTo (0 : Site3D M4) ms) 2 = rcI 2 ms := by
  rw [coord_walkTo, coord_zero]
  rfl

/-- A site is the origin if and only if its three coordinates vanish. -/
theorem site_eq_zero_iff (z : Site3D M4) :
    z = 0 ↔ coord z 0 = 0 ∧ coord z 1 = 0 ∧ coord z 2 = 0 := by
  constructor
  · intro h
    rw [h]
    exact ⟨coord_zero 0, coord_zero 1, coord_zero 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext a
    have hz : coord z a = 0 := by
      fin_cases a
      · exact h0
      · exact h1
      · exact h2
    exact (ZMod.val_eq_zero (z a)).mp hz

/-- The three coordinates of the site reached from the origin vanish. -/
def rcZero (L : List Move) : Bool := rcI 0 L == 0 && rcI 1 L == 0 && rcI 2 L == 0

/-- **Two lists of moves from one site reach the same site.** -/
theorem walkTo_eq_iff (a : Site3D M4) (p1 p2 : List Move) :
    walkTo a p1 = walkTo a p2 ↔ rcZero (p1 ++ p2.map opp) = true := by
  rw [← sub_eq_zero, walkTo_sub, site_eq_zero_iff, coord_walkTo_zero0, coord_walkTo_zero1,
    coord_walkTo_zero2]
  unfold rcZero
  simp [and_assoc]

/-- **The numbers of the walks between two steps given by lists of moves from one site.** -/
theorem nbCount_paths (a : Site3D M4) (ps0 ps : List Move) (m0 m : Move) {n : ℕ}
    (hn : n ≤ 50) :
    nbCount (stepAt (walkTo a ps0) m0) (stepAt (walkTo a ps) m) n =
      tabF n (code m0) (code m) (rcI 0 (ps ++ [m] ++ ps0.map opp))
        (rcI 1 (ps ++ [m] ++ ps0.map opp)) (rcI 2 (ps ++ [m] ++ ps0.map opp)) := by
  have e : walkTo a ps + disp m - walkTo a ps0 = walkTo 0 (ps ++ [m] ++ ps0.map opp) := by
    rw [← walkTo_snoc, walkTo_sub]
  rw [nbCount_stepAt _ _ _ _ hn, e, coord_walkTo_zero0, coord_walkTo_zero1, coord_walkTo_zero2]

/-- The step along `m` from the end of `ps` may be followed by the step along `m'` from the end
of `ps'`. -/
def folB (ps : List Move) (m : Move) (ps' : List Move) (m' : Move) : Bool :=
  rcZero (ps' ++ (ps ++ [m]).map opp) && decide (m' ≠ opp m)

theorem followsW_paths (a : Site3D M4) (ps ps' : List Move) (m m' : Move) :
    followsW (stepAt (walkTo a ps) m) (stepAt (walkTo a ps') m') =
      if folB ps m ps' m' = true then 1 else 0 := by
  rw [followsW_stepAt, ← walkTo_snoc]
  by_cases h : walkTo a ps' = walkTo a (ps ++ [m]) ∧ m' ≠ opp m
  · have hB : folB ps m ps' m' = true := by
      unfold folB
      rw [Bool.and_eq_true]
      exact ⟨(walkTo_eq_iff a _ _).mp h.1, decide_eq_true h.2⟩
    rw [ite_eq_left h, ite_eq_left hB]
  · have hB : ¬folB ps m ps' m' = true := by
      intro hf
      unfold folB at hf
      rw [Bool.and_eq_true] at hf
      exact h ⟨(walkTo_eq_iff a _ _).mpr hf.1, of_decide_eq_true hf.2⟩
    rw [ite_eq_right h, ite_eq_right hB]

/-- A step that ends at the end of a list of moves. -/
theorem rcZero_of_stepDst (a : Site3D M4) (ps : List Move) (m : Move) (pt : List Move)
    (h : stepDst (stepAt (walkTo a ps) m) = walkTo a pt) :
    rcZero (ps ++ [m] ++ pt.map opp) = true := by
  rw [stepDst_stepAt, ← walkTo_snoc] at h
  exact (walkTo_eq_iff a _ _).mp h

/-! ## Section 2. The steps along special links described from one site -/

section Desc

variable {ι : Type*}

/-- The list of moves to the first site of the step along the special link `t` in the direction
`d`: `desc t` holds the list to the first site of one of the two steps and its move. -/
def sPath (desc : ι → List Move × Move) (t : ι) (d : Bool) : List Move :=
  if d = (desc t).2.2 then (desc t).1 else (desc t).1 ++ [(desc t).2]

/-- The move of the step along the special link `t` in the direction `d`. -/
def sMove (desc : ι → List Move × Move) (t : ι) (d : Bool) : Move :=
  if d = (desc t).2.2 then (desc t).2 else opp (desc t).2

theorem step_eq_of_desc (a : Site3D M4) (sp : ι → Link3D M4) (desc : ι → List Move × Move)
    (hdesc : ∀ t, ((sp t, (desc t).2.2) : Step M4) = stepAt (walkTo a (desc t).1) (desc t).2)
    (t : ι) (d : Bool) :
    ((sp t, d) : Step M4) = stepAt (walkTo a (sPath desc t d)) (sMove desc t d) := by
  unfold sPath sMove
  by_cases h : d = (desc t).2.2
  · rw [ite_eq_left h, ite_eq_left h, h]
    exact hdesc t
  · rw [ite_eq_right h, ite_eq_right h, walkTo_snoc, ← revStep_stepAt, ← hdesc t]
    have hd : d = !(desc t).2.2 := by
      revert h
      cases d <;> cases (desc t).2.2 <;> simp
    rw [hd]
    rfl

/-- The class of the steps `(t', d')` and `(t, d)`: the numbers of the walks after `(t, d)` that
`(t', d')` may follow. -/
def clsD (desc : ι → List Move × Move) (t' : ι) (d' : Bool) (t : ι) (d : Bool) : ℕ :=
  clsIdx (code (sMove desc t' d')) (code (sMove desc t d))
    (rcI 0 (sPath desc t d ++ [sMove desc t d] ++ (sPath desc t' d').map opp))
    (rcI 1 (sPath desc t d ++ [sMove desc t d] ++ (sPath desc t' d').map opp))
    (rcI 2 (sPath desc t d ++ [sMove desc t d] ++ (sPath desc t' d').map opp))

theorem nbCount_desc (a : Site3D M4) (sp : ι → Link3D M4) (desc : ι → List Move × Move)
    (hdesc : ∀ t, ((sp t, (desc t).2.2) : Step M4) = stepAt (walkTo a (desc t).1) (desc t).2)
    (t' : ι) (d' : Bool) (t : ι) (d : Bool) {n : ℕ} (hn : n ≤ 50) :
    nbCount ((sp t', d') : Step M4) (sp t, d) n = (tabL (clsD desc t' d' t d)).getD n 0 := by
  have h := nbCount_paths a (sPath desc t' d') (sPath desc t d) (sMove desc t' d')
    (sMove desc t d) hn
  rw [← step_eq_of_desc a sp desc hdesc t' d', ← step_eq_of_desc a sp desc hdesc t d] at h
  exact h

/-- The step `(t, d)` may be followed by the step `(t', d')`. -/
def folD (desc : ι → List Move × Move) (t : ι) (d : Bool) (t' : ι) (d' : Bool) : Bool :=
  folB (sPath desc t d) (sMove desc t d) (sPath desc t' d') (sMove desc t' d')

theorem followsW_desc (a : Site3D M4) (sp : ι → Link3D M4) (desc : ι → List Move × Move)
    (hdesc : ∀ t, ((sp t, (desc t).2.2) : Step M4) = stepAt (walkTo a (desc t).1) (desc t).2)
    (t : ι) (d : Bool) (t' : ι) (d' : Bool) :
    followsW ((sp t, d) : Step M4) (sp t', d') = if folD desc t d t' d' = true then 1 else 0 := by
  have h := followsW_paths a (sPath desc t d) (sPath desc t' d') (sMove desc t d)
    (sMove desc t' d')
  rw [← step_eq_of_desc a sp desc hdesc t d, ← step_eq_of_desc a sp desc hdesc t' d'] at h
  exact h

/-- The step `(t, d)` ends at the end of the list of moves `pt`. -/
def arrD (desc : ι → List Move × Move) (pt : List Move) (t : ι) (d : Bool) : Bool :=
  rcZero (sPath desc t d ++ [sMove desc t d] ++ pt.map opp)

theorem arrD_of_stepDst (a : Site3D M4) (sp : ι → Link3D M4) (desc : ι → List Move × Move)
    (hdesc : ∀ t, ((sp t, (desc t).2.2) : Step M4) = stepAt (walkTo a (desc t).1) (desc t).2)
    (pt : List Move) (t : ι) (d : Bool) (h : stepDst ((sp t, d) : Step M4) = walkTo a pt) :
    arrD desc pt t d = true := by
  rw [step_eq_of_desc a sp desc hdesc t d] at h
  exact rcZero_of_stepDst a _ _ pt h

end Desc

/-! ## Section 3. The numbers of the classes -/

/-- A sum of natural numbers over the lengths under `n`. -/
def hsum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => hsum f n + f n

theorem hsum_eq (f : ℕ → ℕ) (n : ℕ) : hsum f n = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => rw [hsum, Finset.range_zero, Finset.sum_empty]
  | succ k ih => rw [hsum, ih, Finset.sum_range_succ]

/-- The head of the series of a class over `20000 ^ 50`, with the lengths `m + s`, `m < 50`. -/
def headN (c s : ℕ) : ℕ :=
  hsum (fun m ↦ 3267 ^ (m + 1) * 20000 ^ (49 - m) * (tabL c).getD (m + s) 0) 50

theorem head_cast (c s : ℕ) :
    ∑ m ∈ Finset.range 50,
        (3267 / 20000 : ℝ) ^ (m + 1) * (((tabL c).getD (m + s) 0 : ℕ) : ℝ) =
      (headN c s : ℝ) / 20000 ^ 50 := by
  unfold headN
  rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m < 50 := Finset.mem_range.mp hm
  have hq : (20000 : ℝ) ^ 50 = 20000 ^ (m + 1) * 20000 ^ (49 - m) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : (20000 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have h2 : (20000 : ℝ) ^ (49 - m) ≠ 0 := by positivity
  rw [hq, div_pow]
  push_cast
  rw [div_mul_eq_mul_div, div_eq_div_iff h1 (mul_ne_zero h1 h2)]
  ring

/-- Ceilings, in units `1e-9`, of the series of the classes with the lengths from one to
fifty. -/
def S1N : List ℕ :=
  [0, 37616750, 0, 0, 0, 38242952, 49890127, 210051323, 0, 46056626, 46056626, 205539814,
   34296232, 89533558, 61084765, 61914895, 61914895, 88028590, 36463211, 54889511, 40974719,
   45676361, 45676361, 54179853, 31627304, 40316104, 33132272, 35971704, 35971704, 39906995,
   27584200, 32593183, 28293858, 30088692, 30088692, 0, 24574939, 0, 24984048, 0, 0, 0]

/-- Floors, in units `1e-9`, of the series of the classes with the lengths from zero to
forty-nine, one more power of `x`. -/
def S0N : List ℕ :=
  [0, 6144524, 0, 0, 0, 169596815, 8149552, 34311883, 0, 7523349, 7523349, 33574928, 5602118,
   14625135, 9978025, 10113626, 10113626, 14379298, 5956265, 8966201, 6693220, 7461233, 7461233,
   8850278, 5166148, 6585464, 5411985, 5875806, 5875806, 6518636, 4505879, 5324096, 4621801,
   4914987, 4914987, 0, 4014145, 0, 4080972, 0, 0, 0]

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the heads of the series of the 42 classes
theorem headN_bounds : ∀ c < 42,
    headN c 1 * 10 ^ 9 ≤ S1N.getD c 0 * 20000 ^ 50 ∧
      S0N.getD c 0 * 20000 ^ 50 ≤ headN c 0 * 10 ^ 9 := by
  decide +kernel

theorem hbit_le (x : ℕ) : hbit x ≤ 2 := by
  unfold hbit
  split_ifs <;> omega

/-- The class of two steps is a number under `42`. -/
theorem clsIdx_lt (m0 m x0 x1 x2 : ℕ) : clsIdx m0 m x0 x1 x2 < 42 := by
  have h0 := hbit_le x0
  have h1 := hbit_le x1
  have h2 := hbit_le x2
  simp only [clsIdx]
  split_ifs <;> omega

/-- The ceiling of the series of a class, a rational number. -/
def S1Q (c : ℕ) : ℚ := (S1N.getD c 0 : ℚ) / 10 ^ 9

/-- The floor of the series of a class, a rational number. -/
def S0Q (c : ℕ) : ℚ := (S0N.getD c 0 : ℚ) / 10 ^ 9

/-- **The series of a class with the lengths from one to fifty.** -/
theorem S1_le {c : ℕ} (hc : c < 42) :
    ∑ m ∈ Finset.range 50,
        (3267 / 20000 : ℝ) ^ (m + 1) * (((tabL c).getD (m + 1) 0 : ℕ) : ℝ) ≤
      ((S1Q c : ℚ) : ℝ) := by
  have h := (headN_bounds c hc).1
  have h' : (headN c 1 : ℝ) * 10 ^ 9 ≤ (S1N.getD c 0 : ℝ) * 20000 ^ 50 := by exact_mod_cast h
  rw [head_cast c 1]
  unfold S1Q
  push_cast
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h'

/-- **The series of a class with the lengths from zero to forty-nine.** -/
theorem S0_ge {c : ℕ} (hc : c < 42) :
    ((S0Q c : ℚ) : ℝ) ≤
      ∑ m ∈ Finset.range 50,
        (3267 / 20000 : ℝ) ^ (m + 1) * (((tabL c).getD (m + 0) 0 : ℕ) : ℝ) := by
  have h := (headN_bounds c hc).2
  have h' : (S0N.getD c 0 : ℝ) * 20000 ^ 50 ≤ (headN c 0 : ℝ) * 10 ^ 9 := by exact_mod_cast h
  rw [head_cast c 0]
  unfold S0Q
  push_cast
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h'

/-- The tail of a series past the length fifty. -/
def tailQ : ℚ := 18 / 100000

theorem tail_le :
    (3267 / 20000 : ℝ) * (5 * ((5 * (3267 / 20000 : ℝ)) ^ 50 / (1 - 5 * (3267 / 20000)))) ≤
      ((tailQ : ℚ) : ℝ) := by
  unfold tailQ
  norm_num

/-! ## Section 4. The series between the steps along special links -/

section Series

variable {ι : Type*} [Fintype ι]

/-- **The table of the series between the steps along the special links.** -/
def rhoQ (desc : ι → List Move × Move) (t' : ι) (d' : Bool) (t : ι) (d : Bool) : ℚ :=
  (if folD desc t d t' d' = true then 1 else 0) + S1Q (clsD desc t' d' t d) -
    ∑ s : ι × Bool,
      (if folD desc s.1 s.2 t' d' = true then S0Q (clsD desc s.1 s.2 t d) else 0) + tailQ

/-- The walks whose last step is along a special link that `(sp t', d')` may follow are among
the walks of one more step. -/
theorem sum_fol_nbCount_le (a : Site3D M4) (sp : ι → Link3D M4) (hsp : Function.Injective sp)
    (desc : ι → List Move × Move)
    (hdesc : ∀ t, ((sp t, (desc t).2.2) : Step M4) = stepAt (walkTo a (desc t).1) (desc t).2)
    (Dd : Finset (Link3D M4)) (t' : ι) (d' : Bool) (e : Step M4) (m : ℕ) :
    ∑ s : ι × Bool,
        (if folD desc s.1 s.2 t' d' = true then nbCount ((sp s.1, s.2) : Step M4) e m else 0) ≤
      ∑ y : Step M4,
        (if y.1 ∈ nonSea sp Dd then followsW y ((sp t', d') : Step M4) * nbCount y e m
          else 0) := by
  have hinj : Function.Injective fun s : ι × Bool ↦ ((sp s.1, s.2) : Step M4) := by
    intro s s' h
    have h' : ((sp s.1, s.2) : Step M4) = (sp s'.1, s'.2) := h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    exact Prod.ext (hsp h1) h2
  have h1 : ∑ s : ι × Bool,
        (if folD desc s.1 s.2 t' d' = true then nbCount ((sp s.1, s.2) : Step M4) e m else 0) =
      ∑ y ∈ Finset.univ.image fun s : ι × Bool ↦ ((sp s.1, s.2) : Step M4),
        (if y.1 ∈ nonSea sp Dd then followsW y ((sp t', d') : Step M4) * nbCount y e m
          else 0) := by
    rw [Finset.sum_image fun s _ s' _ h ↦ hinj h]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmem : ((sp s.1, s.2) : Step M4).1 ∈ nonSea sp Dd := sp_mem_nonSea sp Dd s.1
    rw [ite_eq_left hmem, followsW_desc a sp desc hdesc s.1 s.2 t' d']
    by_cases hf : folD desc s.1 s.2 t' d' = true
    · rw [ite_eq_left hf, ite_eq_left hf, one_mul]
    · rw [ite_eq_right hf, ite_eq_right hf, zero_mul]
  rw [h1]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **THE STATEMENT. The series of the walks between two steps along special links, by the
table.** -/
theorem corrSer_le_rhoQ (a : Site3D M4) (sp : ι → Link3D M4) (hsp : Function.Injective sp)
    (desc : ι → List Move × Move)
    (hdesc : ∀ t, ((sp t, (desc t).2.2) : Step M4) = stepAt (walkTo a (desc t).1) (desc t).2)
    (t' : ι) (d' : Bool) (t : ι) (d : Bool) (n : ℕ) :
    (3267 / 20000 : ℝ) * corrSer (3267 / 20000) (nonSea sp ∅) (sp t', d') (sp t, d) n +
        (followsW ((sp t, d) : Step M4) (sp t', d') : ℝ) ≤
      ((rhoQ desc t' d' t d : ℚ) : ℝ) := by
  have hx0 : (0 : ℝ) ≤ 3267 / 20000 := by norm_num
  have hx5 : 5 * (3267 / 20000 : ℝ) < 1 := by norm_num
  -- the numbers of the walks whose last step is off the special links
  have htab : ∀ j, j < 50 →
      (corrCount (nonSea sp ∅) ((sp t', d') : Step M4) (sp t, d) j : ℝ) ≤
        ((tabL (clsD desc t' d' t d)).getD (j + 1) 0 : ℕ) -
          ∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
            (((tabL (clsD desc s.1 s.2 t d)).getD (j + 0) 0 : ℕ) : ℝ) else 0) := by
    intro j hj
    have h1 := corrCount_add (nonSea sp ∅) ((sp t', d') : Step M4) (sp t, d) j
    have h2 := sum_fol_nbCount_le a sp hsp desc hdesc ∅ t' d' ((sp t, d) : Step M4) j
    rw [nbCount_desc a sp desc hdesc t' d' t d (by omega : j + 1 ≤ 50)] at h1
    have h3 : ∑ s : ι × Bool,
          (if folD desc s.1 s.2 t' d' = true then nbCount ((sp s.1, s.2) : Step M4) (sp t, d) j
            else 0) =
        ∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
          (tabL (clsD desc s.1 s.2 t d)).getD (j + 0) 0 else 0) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [nbCount_desc a sp desc hdesc s.1 s.2 t d (by omega : j ≤ 50), add_zero]
    rw [h3] at h2
    have h4 : (corrCount (nonSea sp ∅) ((sp t', d') : Step M4) (sp t, d) j : ℝ) +
          ((∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
            (tabL (clsD desc s.1 s.2 t d)).getD (j + 0) 0 else 0) : ℕ) : ℝ) ≤
        ((tabL (clsD desc t' d' t d)).getD (j + 1) 0 : ℕ) := by
      exact_mod_cast (Nat.add_le_add_left h2 _).trans h1.le
    have h5 : ((∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
          (tabL (clsD desc s.1 s.2 t d)).getD (j + 0) 0 else 0) : ℕ) : ℝ) =
        ∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
          (((tabL (clsD desc s.1 s.2 t d)).getD (j + 0) 0 : ℕ) : ℝ) else 0) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hf : folD desc s.1 s.2 t' d' = true
      · rw [ite_eq_left hf, ite_eq_left hf]
      · rw [ite_eq_right hf, ite_eq_right hf, Nat.cast_zero]
    rw [h5] at h4
    linarith
  have hser := corrSer_le_head_tail hx0 hx5 (nonSea sp ∅) ((sp t', d') : Step M4) (sp t, d) 50
    _ htab n
  -- the head of the series
  have hhead : (3267 / 20000 : ℝ) * ∑ j ∈ Finset.range 50, (3267 / 20000 : ℝ) ^ j *
        ((((tabL (clsD desc t' d' t d)).getD (j + 1) 0 : ℕ) : ℝ) -
          ∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
            (((tabL (clsD desc s.1 s.2 t d)).getD (j + 0) 0 : ℕ) : ℝ) else 0)) =
      ∑ j ∈ Finset.range 50, (3267 / 20000 : ℝ) ^ (j + 1) *
          (((tabL (clsD desc t' d' t d)).getD (j + 1) 0 : ℕ) : ℝ) -
        ∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
          ∑ j ∈ Finset.range 50, (3267 / 20000 : ℝ) ^ (j + 1) *
            (((tabL (clsD desc s.1 s.2 t d)).getD (j + 0) 0 : ℕ) : ℝ) else 0) := by
    have e1 : ∀ j : ℕ, (3267 / 20000 : ℝ) * ((3267 / 20000 : ℝ) ^ j *
          ((((tabL (clsD desc t' d' t d)).getD (j + 1) 0 : ℕ) : ℝ) -
            ∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
              (((tabL (clsD desc s.1 s.2 t d)).getD (j + 0) 0 : ℕ) : ℝ) else 0))) =
        (3267 / 20000 : ℝ) ^ (j + 1) *
            (((tabL (clsD desc t' d' t d)).getD (j + 1) 0 : ℕ) : ℝ) -
          ∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
            (3267 / 20000 : ℝ) ^ (j + 1) *
              (((tabL (clsD desc s.1 s.2 t d)).getD (j + 0) 0 : ℕ) : ℝ) else 0) := by
      intro j
      rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, pow_succ]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hf : folD desc s.1 s.2 t' d' = true
        · rw [ite_eq_left hf, ite_eq_left hf]
          ring
        · rw [ite_eq_right hf, ite_eq_right hf, mul_zero, mul_zero]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ e1 j, Finset.sum_sub_distrib,
      Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hf : folD desc s.1 s.2 t' d' = true
    · rw [ite_eq_left hf]
      exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left hf
    · rw [ite_eq_right hf]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right hf
  -- the numbers of the classes
  have hc1 : ∑ m ∈ Finset.range 50,
        (3267 / 20000 : ℝ) ^ (m + 1) *
          (((tabL (clsD desc t' d' t d)).getD (m + 1) 0 : ℕ) : ℝ) ≤
      ((S1Q (clsD desc t' d' t d) : ℚ) : ℝ) := S1_le (clsIdx_lt _ _ _ _ _)
  have hc0 : ∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
        ((S0Q (clsD desc s.1 s.2 t d) : ℚ) : ℝ) else 0) ≤
      ∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
        ∑ j ∈ Finset.range 50, (3267 / 20000 : ℝ) ^ (j + 1) *
          (((tabL (clsD desc s.1 s.2 t d)).getD (j + 0) 0 : ℕ) : ℝ) else 0) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hf : folD desc s.1 s.2 t' d' = true
    · rw [ite_eq_left hf, ite_eq_left hf]
      exact S0_ge (clsIdx_lt _ _ _ _ _)
    · rw [ite_eq_right hf, ite_eq_right hf]
  have hfol : (followsW ((sp t, d) : Step M4) (sp t', d') : ℝ) =
      if folD desc t d t' d' = true then 1 else 0 := by
    rw [followsW_desc a sp desc hdesc t d t' d']
    by_cases hf : folD desc t d t' d' = true
    · rw [ite_eq_left hf, ite_eq_left hf, Nat.cast_one]
    · rw [ite_eq_right hf, ite_eq_right hf, Nat.cast_zero]
  have hmul := mul_le_mul_of_nonneg_left hser hx0
  rw [mul_add, hhead] at hmul
  have htl := tail_le
  have hrho : ((rhoQ desc t' d' t d : ℚ) : ℝ) =
      (if folD desc t d t' d' = true then (1 : ℝ) else 0) +
          ((S1Q (clsD desc t' d' t d) : ℚ) : ℝ) -
        ∑ s : ι × Bool, (if folD desc s.1 s.2 t' d' = true then
          ((S0Q (clsD desc s.1 s.2 t d) : ℚ) : ℝ) else 0) + ((tailQ : ℚ) : ℝ) := by
    unfold rhoQ
    rw [Rat.cast_add, Rat.cast_sub, Rat.cast_add, Rat.cast_sum]
    congr 2
    · congr 1
      by_cases hf : folD desc t d t' d' = true
      · rw [ite_eq_left hf, ite_eq_left hf, Rat.cast_one]
      · rw [ite_eq_right hf, ite_eq_right hf, Rat.cast_zero]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hf : folD desc s.1 s.2 t' d' = true
      · rw [ite_eq_left hf, ite_eq_left hf]
      · rw [ite_eq_right hf, ite_eq_right hf, Rat.cast_zero]
  rw [hrho, hfol]
  linarith

end Series

end Aperanton.SeriesBetweenTheMarkedSteps4D
