/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CubicColdBoxCriterion4D

/-!
# The defect of a box with unequal sides from the cubes

Namespace `Aperanton.DefectOfABoxWithUnequalSidesFromTheCubes4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The box function `logZBox G R β N` of the Wilson weight on the boxes of sides `2 ^ (s μ) * N`,
its defects `boxDefect (logZBox G R β N) i s = 2 log Z(s) - log Z(s + eᵢ)` in every direction,
which are not negative at `β ≥ 0` (`boxDefect_logZBox_nonneg`), and the cubic defect
`cubicDefect G R β L = 16 log Z(L⁴) - log Z((2L)⁴)` (`CubicColdBoxCriterion4D`).

## What it proves

* `boxDensity`, `boxDensity_sub_bump`, `boxDensity_antitone`: THE DENSITY FALLS UNDER EVERY
  DOUBLING. For a function `g` on boxes all of whose defects are not negative, the density
  `g s / 2 ^ (∑ i, s i)` (the value over the volume of the box) of a box `t` with `s ≤ t` in
  every direction is at most the density of `s`.
* `boxDefect_le_density_gap`, `scaled_sub_le_density_gap`: for boxes `c ≤ s` and `s + eᵢ ≤ C`:
  `Dⁱ(s) ≤ 2 ^ (∑ s + 1) · (density c - density C)`; for `c ≤ s`, `t ≤ C` and
  `∑ t = ∑ s + k`: `2 ^ k · g s - g t ≤ 2 ^ (∑ s + k) · (density c - density C)`.
* `density_drop_cubes_le`: between the cubes of exponents `a` and `a + n`, if every cube
  doubling `16 g(j, j, j, j) - g(j+1, j+1, j+1, j+1)` on the way is at most `ε`, the density
  falls by at most `ε / (15 · 16 ^ a)`.
* `cubicDefect_eq_logZBox_constBox`, `logZBox_density_drop_le`: the same for the Wilson box
  function, the cube doublings being `cubicDefect G R β (2 ^ (a + j) * N)`.
* `boxDefect_logZBox_le_of_cold_cubes`: THE DEFECT OF A BOX WITH UNEQUAL SIDES FROM THE CUBES.
  At `β ≥ 0`, for a box `s` all of whose sides lie between the cubes of exponents `a` and
  `a + n` (the doubled side included), and `cubicDefect ≤ ε` on the `n` cubes of exponents `a`
  to `a + n - 1`: in every direction `i`,
  `boxDefect (logZBox G R β N) i s ≤ 2 ^ (∑ s + 1) · ε / (15 · 16 ^ a)`:
  twice the volume of the box in units of the smallest cube, times `ε / 15`.
* `scaled_logZBox_sub_le_of_cold_cubes`: for boxes `s`, `t` between the same cubes with
  `∑ t = ∑ s + k`: `2 ^ k · log Z(s) - log Z(t) ≤ 2 ^ (∑ s + k) · ε / (15 · 16 ^ a)`.

The module `SwapDefectEverySide` holds the factor `b' / b` for one transverse side at any sides
(`dfc_transverse_growth`); here the factor is the volume, for every direction and for the scaled
comparison of two boxes, on the boxes of sides `2 ^ (s μ) * N`.

## The proofs

`density s - density (s + eᵢ) = Dⁱ(s) / 2 ^ (∑ s + 1) ≥ 0`; a box `t ≥ s` is reached from `s` one
axis at a time. The fall between two cubes is the sum of the cube doublings over `16 ^ (j + 1)`,
a geometric sum.
-/

set_option autoImplicit false

open SwapDefectSpine (Box bump boxDefect)
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.CubicColdBoxCriterion4D

namespace Aperanton.DefectOfABoxWithUnequalSidesFromTheCubes4D

noncomputable section

/-! ## Part 1. Boxes: one axis raised, and the sum of the exponents -/

lemma bump_apply_self {d : ℕ} (s : Box d) (i : Fin d) (k : ℕ) : bump s i k i = s i + k := by
  unfold bump
  rw [Function.update_self]

lemma bump_apply_of_ne {d : ℕ} (s : Box d) {i j : Fin d} (h : j ≠ i) (k : ℕ) :
    bump s i k j = s j := by
  unfold bump
  rw [Function.update_of_ne h]

lemma le_bump {d : ℕ} (s : Box d) (i : Fin d) (k : ℕ) (j : Fin d) : s j ≤ bump s i k j := by
  by_cases h : j = i
  · rw [h, bump_apply_self]
    exact Nat.le_add_right _ _
  · rw [bump_apply_of_ne s h]

lemma bump_mono {d : ℕ} {s t : Box d} (h : ∀ j, s j ≤ t j) (i : Fin d) (k : ℕ) (j : Fin d) :
    bump s i k j ≤ bump t i k j := by
  by_cases hj : j = i
  · rw [hj, bump_apply_self, bump_apply_self]
    exact Nat.add_le_add_right (h i) k
  · rw [bump_apply_of_ne s hj, bump_apply_of_ne t hj]
    exact h j

lemma bump_zero {d : ℕ} (s : Box d) (i : Fin d) : bump s i 0 = s := by
  unfold bump
  rw [add_zero, Function.update_eq_self]

lemma bump_succ {d : ℕ} (s : Box d) (i : Fin d) (k : ℕ) :
    bump s i (k + 1) = bump (bump s i k) i 1 := by
  unfold bump
  rw [Function.update_idem, Function.update_self, add_assoc]

/-- The sum of the exponents of a box with one axis raised by `k`. -/
lemma sum_bump {d : ℕ} (s : Box d) (i : Fin d) (k : ℕ) : ∑ j, bump s i k j = ∑ j, s j + k := by
  have h : ∀ j, bump s i k j = s j + (if j = i then k else 0) := by
    intro j
    by_cases hj : j = i
    · rw [hj, bump_apply_self, ite_eq_left rfl]
    · rw [bump_apply_of_ne s hj, ite_eq_right hj, add_zero]
  calc ∑ j, bump s i k j = ∑ j, (s j + (if j = i then k else 0)) :=
        Finset.sum_congr rfl (fun j _ ↦ h j)
    _ = ∑ j, s j + ∑ j, (if j = i then k else 0) := Finset.sum_add_distrib
    _ = ∑ j, s j + k := by simp

/-- The box with the same exponent on every axis: a cube. -/
def constBox (n : ℕ) : Box 4 := fun _ ↦ n

lemma sum_constBox (n : ℕ) : ∑ μ, constBox n μ = 4 * n := by
  simp [constBox]

/-! ## Part 2. The density of a function on boxes -/

/-- The density of a function on boxes: its value over the volume `2 ^ (∑ i, s i)` of the box. -/
def boxDensity {d : ℕ} (g : Box d → ℝ) (s : Box d) : ℝ := g s / 2 ^ (∑ i, s i)

/-- The fall of the density when one axis is doubled is the defect over twice the volume. -/
lemma boxDensity_sub_bump {d : ℕ} (g : Box d → ℝ) (s : Box d) (i : Fin d) :
    boxDensity g s - boxDensity g (bump s i 1) = boxDefect g i s / 2 ^ (∑ j, s j + 1) := by
  unfold boxDensity boxDefect
  rw [sum_bump, pow_succ]
  ring

lemma boxDensity_bump_one_le {d : ℕ} (g : Box d → ℝ) (hpos : ∀ i s, 0 ≤ boxDefect g i s)
    (s : Box d) (i : Fin d) : boxDensity g (bump s i 1) ≤ boxDensity g s := by
  have h := boxDensity_sub_bump g s i
  have h0 : 0 ≤ boxDefect g i s / 2 ^ (∑ j, s j + 1) := div_nonneg (hpos i s) (by positivity)
  linarith

lemma boxDensity_bump_le {d : ℕ} (g : Box d → ℝ) (hpos : ∀ i s, 0 ≤ boxDefect g i s)
    (s : Box d) (i : Fin d) (k : ℕ) : boxDensity g (bump s i k) ≤ boxDensity g s := by
  induction k with
  | zero => rw [bump_zero]
  | succ k ih =>
    rw [bump_succ]
    exact (boxDensity_bump_one_le g hpos (bump s i k) i).trans ih

/-- **THE DENSITY FALLS UNDER EVERY DOUBLING.** For a function on boxes all of whose defects are
not negative, a box that is at least as large in every direction has at most the density. -/
theorem boxDensity_antitone {d : ℕ} (g : Box d → ℝ) (hpos : ∀ i s, 0 ≤ boxDefect g i s)
    {s t : Box d} (hst : ∀ i, s i ≤ t i) : boxDensity g t ≤ boxDensity g s := by
  have key : ∀ (S : Finset (Fin d)) (u : Box d), (∀ i, s i ≤ u i) → (∀ i, i ∉ S → u i = s i) →
      boxDensity g u ≤ boxDensity g s := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u _ hout
      have hus : u = s := funext fun i ↦ hout i (Finset.notMem_empty i)
      rw [hus]
    | insert i S _ ih =>
      intro u hle hout
      have h1 : boxDensity g (Function.update u i (s i)) ≤ boxDensity g s := by
        refine ih (Function.update u i (s i)) (fun j ↦ ?_) (fun j hj ↦ ?_)
        · by_cases hji : j = i
          · rw [hji, Function.update_self]
          · rw [Function.update_of_ne hji]
            exact hle j
        · by_cases hji : j = i
          · rw [hji, Function.update_self]
          · rw [Function.update_of_ne hji]
            exact hout j (fun hmem ↦ (Finset.mem_insert.mp hmem).elim hji hj)
      have h2 : bump (Function.update u i (s i)) i (u i - s i) = u := by
        unfold bump
        rw [Function.update_idem, Function.update_self, Nat.add_sub_cancel' (hle i),
          Function.update_eq_self]
      have h3 := boxDensity_bump_le g hpos (Function.update u i (s i)) i (u i - s i)
      rw [h2] at h3
      exact h3.trans h1
  exact key Finset.univ t hst (fun i hi ↦ absurd (Finset.mem_univ i) hi)

/-- A defect from the fall of the density between two boxes that enclose the doubling. -/
theorem boxDefect_le_density_gap {d : ℕ} (g : Box d → ℝ) (hpos : ∀ i s, 0 ≤ boxDefect g i s)
    {c s C : Box d} (i : Fin d) (hcs : ∀ j, c j ≤ s j) (hsC : ∀ j, bump s i 1 j ≤ C j) :
    boxDefect g i s ≤ 2 ^ (∑ j, s j + 1) * (boxDensity g c - boxDensity g C) := by
  have h1 := boxDensity_sub_bump g s i
  have h2 := boxDensity_antitone g hpos hcs
  have h3 := boxDensity_antitone g hpos hsC
  have hP : (0 : ℝ) < 2 ^ (∑ j, s j + 1) := by positivity
  have h4 : boxDefect g i s =
      (boxDensity g s - boxDensity g (bump s i 1)) * 2 ^ (∑ j, s j + 1) := by
    rw [h1, div_mul_cancel₀ _ hP.ne']
  rw [h4, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) hP.le

/-- The scaled comparison of two boxes from the fall of the density between two boxes that
enclose them. -/
theorem scaled_sub_le_density_gap {d : ℕ} (g : Box d → ℝ) (hpos : ∀ i s, 0 ≤ boxDefect g i s)
    {c s t C : Box d} (k : ℕ) (hcs : ∀ j, c j ≤ s j) (htC : ∀ j, t j ≤ C j)
    (hk : ∑ j, t j = ∑ j, s j + k) :
    2 ^ k * g s - g t ≤ 2 ^ (∑ j, s j + k) * (boxDensity g c - boxDensity g C) := by
  have h2 := boxDensity_antitone g hpos hcs
  have h3 := boxDensity_antitone g hpos htC
  have hP : (0 : ℝ) < 2 ^ (∑ j, s j + k) := by positivity
  have e1 : boxDensity g s * 2 ^ (∑ j, s j) = g s :=
    div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)
  have e2 : boxDensity g t * 2 ^ (∑ j, s j + k) = g t := by
    rw [← hk]
    exact div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)
  have h4 : 2 ^ k * g s - g t =
      2 ^ (∑ j, s j + k) * (boxDensity g s - boxDensity g t) := by
    rw [← e1, ← e2, pow_add]
    ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left (by linarith) hP.le

/-! ## Part 3. The fall of the density between two cubes -/

lemma boxDensity_constBox (g : Box 4 → ℝ) (a : ℕ) :
    boxDensity g (constBox a) = g (constBox a) / 16 ^ a := by
  unfold boxDensity
  rw [sum_constBox, pow_mul]
  norm_num

/-- **The fall of the density between two cubes.** If every cube doubling between the cubes of
exponents `a` and `a + n` is at most `ε`, the density falls by at most `ε / (15 · 16 ^ a)`. -/
theorem density_drop_cubes_le (g : Box 4 → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (a n : ℕ)
    (h : ∀ j, j < n → 16 * g (constBox (a + j)) - g (constBox (a + j + 1)) ≤ ε) :
    boxDensity g (constBox a) - boxDensity g (constBox (a + n)) ≤ ε / (15 * 16 ^ a) := by
  have key : ∀ m : ℕ,
      (∀ j, j < m → 16 * g (constBox (a + j)) - g (constBox (a + j + 1)) ≤ ε) →
      boxDensity g (constBox a) - boxDensity g (constBox (a + m)) ≤
        ε / 15 * (1 / 16 ^ a - 1 / 16 ^ (a + m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have h1 := ih (fun j hj ↦ hm j (Nat.lt_succ_of_lt hj))
      have h2 := hm m (Nat.lt_succ_self m)
      have e1 : boxDensity g (constBox (a + m)) - boxDensity g (constBox (a + m + 1)) =
          (16 * g (constBox (a + m)) - g (constBox (a + m + 1))) / 16 ^ (a + m + 1) := by
        rw [boxDensity_constBox, boxDensity_constBox, pow_succ]
        ring
      have e2 : (16 * g (constBox (a + m)) - g (constBox (a + m + 1))) / 16 ^ (a + m + 1) ≤
          ε / 16 ^ (a + m + 1) := div_le_div_of_nonneg_right h2 (by positivity)
      have e3 : ε / 15 * (1 / 16 ^ a - 1 / 16 ^ (a + m)) + ε / 16 ^ (a + m + 1) =
          ε / 15 * (1 / 16 ^ a - 1 / 16 ^ (a + m + 1)) := by
        rw [pow_succ]
        ring
      have h5 : boxDensity g (constBox (a + m)) - boxDensity g (constBox (a + m + 1)) ≤
          ε / 16 ^ (a + m + 1) := by
        rw [e1]
        exact e2
      change boxDensity g (constBox a) - boxDensity g (constBox (a + m + 1)) ≤
        ε / 15 * (1 / 16 ^ a - 1 / 16 ^ (a + m + 1))
      rw [← e3]
      linarith
  have hk := key n h
  have hnn : 0 ≤ ε / 15 * (1 / 16 ^ (a + n)) :=
    mul_nonneg (div_nonneg hε (by norm_num)) (by positivity)
  have e : ε / 15 * (1 / 16 ^ a - 1 / 16 ^ (a + n)) =
      ε / (15 * 16 ^ a) - ε / 15 * (1 / 16 ^ (a + n)) := by ring
  linarith

/-! ## Part 4. The Wilson box function -/

section Wilson

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The cubic defect of the cube of side `2 ^ n * N` in the box function over the base `N`. -/
theorem cubicDefect_eq_logZBox_constBox {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    [NeZero N] (n : ℕ) :
    cubicDefect G R β (2 ^ n * N) =
      16 * logZBox G R β N (constBox n) - logZBox G R β N (constBox (n + 1)) := by
  have hpos : 0 < 2 ^ n * N :=
    Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero n two_ne_zero) (NeZero.ne N))
  have hinst : NeZero (2 ^ n * N) := ⟨hpos.ne'⟩
  have hinst2 : NeZero (2 * (2 ^ n * N)) := ⟨(Nat.mul_pos two_pos hpos).ne'⟩
  unfold cubicDefect
  simp only [hpos, ↓reduceDIte]
  unfold logZBox
  have h0 : cube4 (2 ^ n * N) = sideOf N (constBox n) := by
    funext μ
    rfl
  have h1 : cube4 (2 * (2 ^ n * N)) = sideOf N (constBox (n + 1)) := by
    funext μ
    change 2 * (2 ^ n * N) = 2 ^ (n + 1) * N
    rw [pow_succ]
    ring
  rw [wilsonPartition4D_congr_sides G h0, wilsonPartition4D_congr_sides G h1]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The fall of the density of the Wilson box function between two cubes**, from the cubic
defects of the cubes between them. -/
theorem logZBox_density_drop_le {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) [NeZero N]
    {ε : ℝ} (hε : 0 ≤ ε) (a n : ℕ)
    (hcold : ∀ j, j < n → cubicDefect G R β (2 ^ (a + j) * N) ≤ ε) :
    boxDensity (logZBox G R β N) (constBox a) - boxDensity (logZBox G R β N) (constBox (a + n)) ≤
      ε / (15 * 16 ^ a) :=
  density_drop_cubes_le (logZBox G R β N) hε a n (fun j hj ↦ by
    rw [← cubicDefect_eq_logZBox_constBox G R β N (a + j)]
    exact hcold j hj)

/-- **THE DEFECT OF A BOX WITH UNEQUAL SIDES FROM THE CUBES.** At a coupling `β ≥ 0`, for a box
`s` whose sides, the doubled side included, lie between the cubes of exponents `a` and `a + n`,
and cubic defects at most `ε` on the cubes between them: the defect of `s` in every direction is
at most twice the volume of the box in units of the smallest cube, times `ε / 15`. -/
theorem boxDefect_logZBox_le_of_cold_cubes {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (a n : ℕ)
    (hcold : ∀ j, j < n → cubicDefect G R β (2 ^ (a + j) * N) ≤ ε)
    (i : Fin 4) (s : Box 4) (hlow : ∀ μ, a ≤ s μ) (hhigh : ∀ μ, bump s i 1 μ ≤ a + n) :
    boxDefect (logZBox G R β N) i s ≤ 2 ^ (∑ μ, s μ + 1) * (ε / (15 * 16 ^ a)) := by
  have hpos := boxDefect_logZBox_nonneg G R hβ N
  have h1 := boxDefect_le_density_gap (logZBox G R β N) hpos (c := constBox a)
    (C := constBox (a + n)) i hlow hhigh
  have h2 := logZBox_density_drop_le G R β N hε a n hcold
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **The scaled comparison of two boxes from the cubes.** For boxes `s`, `t` between the cubes of
exponents `a` and `a + n` with `∑ t = ∑ s + k`:
`2 ^ k · log Z(s) - log Z(t) ≤ 2 ^ (∑ s + k) · ε / (15 · 16 ^ a)`. -/
theorem scaled_logZBox_sub_le_of_cold_cubes {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (a n : ℕ)
    (hcold : ∀ j, j < n → cubicDefect G R β (2 ^ (a + j) * N) ≤ ε)
    (s t : Box 4) (k : ℕ) (hlow : ∀ μ, a ≤ s μ) (hhigh : ∀ μ, t μ ≤ a + n)
    (hk : ∑ μ, t μ = ∑ μ, s μ + k) :
    2 ^ k * logZBox G R β N s - logZBox G R β N t ≤
      2 ^ (∑ μ, s μ + k) * (ε / (15 * 16 ^ a)) := by
  have hpos := boxDefect_logZBox_nonneg G R hβ N
  have h1 := scaled_sub_le_density_gap (logZBox G R β N) hpos (c := constBox a)
    (C := constBox (a + n)) k hlow hhigh hk
  have h2 := logZBox_density_drop_le G R β N hε a n hcold
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

end Wilson

end

end Aperanton.DefectOfABoxWithUnequalSidesFromTheCubes4D
