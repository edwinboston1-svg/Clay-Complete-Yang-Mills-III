/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl

/-!
# A potential of a closed lattice two-form on a cube with norm of the order of the side

Namespace `Aperanton.PotentialOfAClosedLatticeTwoFormOnACubeWithNormOfTheOrderOfTheSide4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The box `boxZ4`, the curl `fieldStrengthZ4` and the defect `bianchiDefectZ4` of the integer
lattice of four dimensions (the module `WeitzenbockLatticeGreenTent4D`), the planes `Plane` of
root 1747 and the sums along a line `throughLine` with the length `spanLength r = 2 r + 1` of
root 1829.

## What it proves

1. `prim`, `fwdDiff_prim_same`, `fwdDiff_prim_ne`, `prim_fwdDiff`: THE PRIMITIVE ALONG ONE AXIS
   WITH THE MEAN ZERO ON EVERY LINE OF THE BOX. Its difference along the axis is the function at
   the sites from the lower face of the box on; its difference along another axis is the primitive
   of the difference; and the primitive of a difference is the function less its mean on the line.
2. `sum_sq_prim_le`: the sum over the box of the squares of the primitive is at most
   `4 * (2 r + 1) ^ 2` times that of the function.
3. `pot`, `fieldStrength_pot`: THE POTENTIAL. For a skew family `G` whose defect `bianchiDefectZ4`
   is zero at the cubes of the box of the radius `r`, the link function `pot r G` (no component
   along the axis `0`) has the curl `G i j x` at every face `i < j` with all corners in the box.
4. `sum_sq_pot_le`: THE NORM. The sum over the box of the squares of the four components of
   `pot r G` is at most `12 * (2 r + 1) ^ 2` times the sum over the box of the squares of the six
   components of `G`.

## The row

The lemma of Poincaré on a cube of the lattice in the form a cutoff of the potential asks for:
the potential is bounded in the sum of squares by the side of the cube times the form. The gauge
is the axial one, with the mean taken off on every line, so that no value at one face of the cube
enters the bound.

## The constants

For the constant family `G 0 1 = 1` the potential is `x 0` along the axis `1`, and its sum of
squares over the box is `r (r + 1) / 3` times that of `G`. The constant `12 * (2 r + 1) ^ 2` is
162 times that value at `r = 1` and tends to 144 times that value at large `r`.

## The controls

For a family with `G 0 1 = G 0 2 = 0` that is not closed, the curl of `pot r G` in the plane
`(1, 2)` is the mean of `G 1 2` over the line of the axis `0`, not `G 1 2`. At a site below the
lower face of the box the sum along the axis is empty and the difference of the primitive along
its axis is not the function.

## The field it works towards

The lower bound of the variance of the observable of the core of the free lattice field by the
field of the boundary on the core, with a constant that does not hold the side: the reference law
of the first conjunct of `CoverSpanningCutSetLayer2AHyp` (the premise `h2A` of root 1594) and of
the joint moment clause in the third premise of root 1594.

## The proofs

The potential: `A 0 = 0`, `A 1` the primitive of `G 0 1` along the axis `0`, `A 2` the primitive
of `G 0 2` along `0` plus the mean over `0` of the primitive of `G 1 2` along `1`, `A 3` the
primitive of `G 0 3` along `0` plus the mean over `0` of the primitive of `G 1 3` along `1` plus
the mean over `0` and `1` of the primitive of `G 2 3` along `2`. In a plane `(0, j)` the means do
not depend on `x 0`. In a plane `(i, j)` with `0 < i` the zero defect writes the difference of two
components as a difference along an earlier axis, whose primitive is the component less its mean
(`prim_fwdDiff`), and the mean is the term the later part of the potential adds. The norm: the
inequality of Cauchy and Schwarz along a line (`sq_lineSum_le`), the mean (`sq_lineAvg_le`) and
`line_total` of root 1829.
-/

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl (interval spanLength throughLine
  updated line_total)

namespace Aperanton.PotentialOfAClosedLatticeTwoFormOnACubeWithNormOfTheOrderOfTheSide4D

noncomputable section

/-! ## Section 1. Shifts and updates of one coordinate -/

theorem shift_apply (x : SiteZ4) (i k : Fin 4) :
    shiftZ4 x i k = x k + if k = i then 1 else 0 := rfl

theorem shift_same (x : SiteZ4) (i : Fin 4) : shiftZ4 x i i = x i + 1 := by
  rw [shift_apply, ite_eq_left rfl]

theorem shift_ne (x : SiteZ4) {i k : Fin 4} (h : k ≠ i) : shiftZ4 x i k = x k := by
  rw [shift_apply, ite_eq_right h, add_zero]

theorem update_shift_same (x : SiteZ4) (i : Fin 4) (a : ℤ) :
    Function.update (shiftZ4 x i) i a = Function.update x i a := by
  funext k
  by_cases hk : k = i
  · rw [hk, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hk, Function.update_of_ne hk, shift_ne x hk]

theorem update_shift_ne (x : SiteZ4) {i j : Fin 4} (hij : j ≠ i) (a : ℤ) :
    Function.update (shiftZ4 x j) i a = shiftZ4 (Function.update x i a) j := by
  funext k
  by_cases hk : k = i
  · rw [hk, Function.update_self, shift_ne _ hij.symm, Function.update_self]
  · rw [Function.update_of_ne hk, shift_apply, shift_apply, Function.update_of_ne hk]

theorem shift_update (x : SiteZ4) (i : Fin 4) (a : ℤ) :
    shiftZ4 (Function.update x i a) i = Function.update x i (a + 1) := by
  funext k
  by_cases hk : k = i
  · rw [hk, shift_same, Function.update_self, Function.update_self]
  · rw [shift_ne _ hk, Function.update_of_ne hk, Function.update_of_ne hk]

theorem fwdDiff_add (j : Fin 4) (u v : SiteZ4 → ℝ) (x : SiteZ4) :
    fwdDiffZ4 j (fun y ↦ u y + v y) x = fwdDiffZ4 j u x + fwdDiffZ4 j v x := by
  unfold fwdDiffZ4
  ring

theorem fwdDiff_zero (j : Fin 4) (x : SiteZ4) : fwdDiffZ4 j (fun _ ↦ (0 : ℝ)) x = 0 :=
  sub_self 0

/-! ## Section 2. The sum, the mean and the primitive along one axis -/

/-- The sum of `g` along the axis `i` from the lower end of the box to the site. -/
def lineSum (r : ℕ) (i : Fin 4) (g : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  ∑ a ∈ Finset.Ico (-(r : ℤ)) (x i), g (Function.update x i a)

/-- The mean of `g` over the line of the box along the axis `i`. -/
def lineAvg (r : ℕ) (i : Fin 4) (g : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  (spanLength r)⁻¹ * throughLine r i g x

/-- The primitive of `g` along the axis `i` with the mean zero on every line of the box. -/
def prim (r : ℕ) (i : Fin 4) (g : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  lineSum r i g x - lineAvg r i (lineSum r i g) x

theorem spanLength_pos (r : ℕ) : 0 < spanLength r := by
  unfold spanLength
  positivity

theorem card_interval (r : ℕ) : ((interval r).card : ℝ) = spanLength r := by
  rw [interval, Int.card_Icc, spanLength]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

theorem fwdDiff_lineSum_same {r : ℕ} {i : Fin 4} (g : SiteZ4 → ℝ) {x : SiteZ4}
    (hx : -(r : ℤ) ≤ x i) : fwdDiffZ4 i (lineSum r i g) x = g x := by
  have e : Finset.Ico (-(r : ℤ)) (x i + 1) = insert (x i) (Finset.Ico (-(r : ℤ)) (x i)) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  change lineSum r i g (shiftZ4 x i) - lineSum r i g x = g x
  unfold lineSum
  rw [shift_same, e, Finset.sum_insert (by simp)]
  simp only [update_shift_same, Function.update_eq_self]
  ring

theorem fwdDiff_lineSum_ne {r : ℕ} {i j : Fin 4} (hij : j ≠ i) (g : SiteZ4 → ℝ) (x : SiteZ4) :
    fwdDiffZ4 j (lineSum r i g) x = lineSum r i (fwdDiffZ4 j g) x := by
  change lineSum r i g (shiftZ4 x j) - lineSum r i g x = lineSum r i (fwdDiffZ4 j g) x
  unfold lineSum
  rw [shift_ne x hij.symm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [update_shift_ne x hij, fwdDiffZ4]

theorem throughLine_shift_same (r : ℕ) (i : Fin 4) (g : SiteZ4 → ℝ) (x : SiteZ4) :
    throughLine r i g (shiftZ4 x i) = throughLine r i g x := by
  unfold throughLine
  simp only [update_shift_same]

theorem fwdDiff_lineAvg_same (r : ℕ) (i : Fin 4) (g : SiteZ4 → ℝ) (x : SiteZ4) :
    fwdDiffZ4 i (lineAvg r i g) x = 0 := by
  change lineAvg r i g (shiftZ4 x i) - lineAvg r i g x = 0
  unfold lineAvg
  rw [throughLine_shift_same, sub_self]

theorem fwdDiff_lineAvg_ne {r : ℕ} {i j : Fin 4} (hij : j ≠ i) (g : SiteZ4 → ℝ) (x : SiteZ4) :
    fwdDiffZ4 j (lineAvg r i g) x = lineAvg r i (fwdDiffZ4 j g) x := by
  change lineAvg r i g (shiftZ4 x j) - lineAvg r i g x = lineAvg r i (fwdDiffZ4 j g) x
  unfold lineAvg throughLine
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [update_shift_ne x hij, fwdDiffZ4]

/-- **THE PRIMITIVE HAS THE DIFFERENCE `g`** along its axis, from the lower end of the box on. -/
theorem fwdDiff_prim_same {r : ℕ} {i : Fin 4} (g : SiteZ4 → ℝ) {x : SiteZ4}
    (hx : -(r : ℤ) ≤ x i) : fwdDiffZ4 i (prim r i g) x = g x := by
  have h1 : lineSum r i g (shiftZ4 x i) - lineSum r i g x = g x := fwdDiff_lineSum_same g hx
  have h2 : lineAvg r i (lineSum r i g) (shiftZ4 x i) - lineAvg r i (lineSum r i g) x = 0 :=
    fwdDiff_lineAvg_same r i (lineSum r i g) x
  change prim r i g (shiftZ4 x i) - prim r i g x = g x
  unfold prim
  linarith

/-- The primitive along one axis commutes with the differences along the other axes. -/
theorem fwdDiff_prim_ne {r : ℕ} {i j : Fin 4} (hij : j ≠ i) (g : SiteZ4 → ℝ) (x : SiteZ4) :
    fwdDiffZ4 j (prim r i g) x = prim r i (fwdDiffZ4 j g) x := by
  have e : fwdDiffZ4 j (lineSum r i g) = lineSum r i (fwdDiffZ4 j g) :=
    funext fun y ↦ fwdDiff_lineSum_ne hij g y
  have h1 : lineSum r i g (shiftZ4 x j) - lineSum r i g x = lineSum r i (fwdDiffZ4 j g) x :=
    fwdDiff_lineSum_ne hij g x
  have h2 : lineAvg r i (lineSum r i g) (shiftZ4 x j) - lineAvg r i (lineSum r i g) x =
      lineAvg r i (lineSum r i (fwdDiffZ4 j g)) x := by
    have h := fwdDiff_lineAvg_ne (r := r) hij (lineSum r i g) x
    rw [e] at h
    exact h
  change prim r i g (shiftZ4 x j) - prim r i g x = prim r i (fwdDiffZ4 j g) x
  unfold prim
  linarith

theorem sum_Ico_fwd_nat (u : ℤ → ℝ) (r n : ℕ) :
    ∑ a ∈ Finset.Ico (-(r : ℤ)) (-(r : ℤ) + n), (u (a + 1) - u a) =
      u (-(r : ℤ) + n) - u (-(r : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e2 : -(r : ℤ) + ((n + 1 : ℕ) : ℤ) = -(r : ℤ) + n + 1 := by
      push_cast
      ring
    have e : Finset.Ico (-(r : ℤ)) (-(r : ℤ) + n + 1) =
        insert (-(r : ℤ) + n) (Finset.Ico (-(r : ℤ)) (-(r : ℤ) + n)) := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [e2, e, Finset.sum_insert (by simp), ih]
    ring

theorem sum_Ico_fwd (u : ℤ → ℝ) (r : ℕ) {c : ℤ} (hc : -(r : ℤ) ≤ c) :
    ∑ a ∈ Finset.Ico (-(r : ℤ)) c, (u (a + 1) - u a) = u c - u (-(r : ℤ)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = -(r : ℤ) + n := ⟨(c + r).toNat, by omega⟩
  exact sum_Ico_fwd_nat u r n

theorem lineSum_fwdDiff {r : ℕ} {i : Fin 4} (f : SiteZ4 → ℝ) {x : SiteZ4}
    (hx : -(r : ℤ) ≤ x i) :
    lineSum r i (fwdDiffZ4 i f) x = f x - f (Function.update x i (-(r : ℤ))) := by
  have h : ∑ a ∈ Finset.Ico (-(r : ℤ)) (x i),
      (f (Function.update x i (a + 1)) - f (Function.update x i a)) =
        f (Function.update x i (x i)) - f (Function.update x i (-(r : ℤ))) :=
    sum_Ico_fwd (fun a ↦ f (Function.update x i a)) r hx
  rw [Function.update_eq_self] at h
  rw [← h]
  unfold lineSum
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fwdDiffZ4, shift_update]

/-- **THE PRIMITIVE OF A DIFFERENCE** along its axis is the function less its mean on the line. -/
theorem prim_fwdDiff {r : ℕ} {i : Fin 4} (f : SiteZ4 → ℝ) {x : SiteZ4}
    (hx : -(r : ℤ) ≤ x i) : prim r i (fwdDiffZ4 i f) x = f x - lineAvg r i f x := by
  have h1 : throughLine r i (lineSum r i (fwdDiffZ4 i f)) x =
      throughLine r i f x - spanLength r * f (Function.update x i (-(r : ℤ))) := by
    unfold throughLine
    rw [← card_interval, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc' : -(r : ℤ) ≤ (Function.update x i c) i := by
      rw [Function.update_self]
      exact (Finset.mem_Icc.mp hc).1
    rw [lineSum_fwdDiff f hc', Function.update_idem]
  unfold prim lineAvg
  rw [h1, lineSum_fwdDiff f hx, mul_sub, ← mul_assoc, inv_mul_cancel₀ (spanLength_pos r).ne',
    one_mul]
  ring

theorem lineSum_congr {r : ℕ} {i : Fin 4} {g g' : SiteZ4 → ℝ} {x : SiteZ4}
    (h : ∀ a ∈ Finset.Ico (-(r : ℤ)) (x i),
      g (Function.update x i a) = g' (Function.update x i a)) :
    lineSum r i g x = lineSum r i g' x :=
  Finset.sum_congr rfl h

theorem lineAvg_congr {r : ℕ} {i : Fin 4} {g g' : SiteZ4 → ℝ} {x : SiteZ4}
    (h : ∀ a ∈ interval r, g (Function.update x i a) = g' (Function.update x i a)) :
    lineAvg r i g x = lineAvg r i g' x := by
  unfold lineAvg throughLine
  rw [Finset.sum_congr rfl h]

theorem prim_congr {r : ℕ} {i : Fin 4} {g g' : SiteZ4 → ℝ} {x : SiteZ4} (hx : x i ≤ r)
    (h : ∀ a ∈ Finset.Ico (-(r : ℤ)) r,
      g (Function.update x i a) = g' (Function.update x i a)) :
    prim r i g x = prim r i g' x := by
  have h1 : lineSum r i g x = lineSum r i g' x :=
    lineSum_congr fun a ha ↦ h a (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.trans_le hx⟩)
  have h2 : lineAvg r i (lineSum r i g) x = lineAvg r i (lineSum r i g') x :=
    lineAvg_congr fun c hc ↦ lineSum_congr fun a ha ↦ by
      rw [Function.update_self] at ha
      rw [Function.update_idem]
      exact h a (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.trans_le (Finset.mem_Icc.mp hc).2⟩)
  unfold prim
  rw [h1, h2]

theorem lineSum_sub (r : ℕ) (i : Fin 4) (g g' : SiteZ4 → ℝ) (x : SiteZ4) :
    lineSum r i (fun y ↦ g y - g' y) x = lineSum r i g x - lineSum r i g' x := by
  unfold lineSum
  rw [Finset.sum_sub_distrib]

theorem lineAvg_sub (r : ℕ) (i : Fin 4) (g g' : SiteZ4 → ℝ) (x : SiteZ4) :
    lineAvg r i (fun y ↦ g y - g' y) x = lineAvg r i g x - lineAvg r i g' x := by
  unfold lineAvg throughLine
  rw [Finset.sum_sub_distrib, mul_sub]

theorem prim_sub (r : ℕ) (i : Fin 4) (g g' : SiteZ4 → ℝ) (x : SiteZ4) :
    prim r i (fun y ↦ g y - g' y) x = prim r i g x - prim r i g' x := by
  have e : lineSum r i (fun y ↦ g y - g' y) = fun y ↦ lineSum r i g y - lineSum r i g' y :=
    funext fun y ↦ lineSum_sub r i g g' y
  have h1 := lineSum_sub r i g g' x
  have h2 : lineAvg r i (lineSum r i (fun y ↦ g y - g' y)) x =
      lineAvg r i (lineSum r i g) x - lineAvg r i (lineSum r i g') x := by
    rw [e, lineAvg_sub]
  unfold prim
  rw [h1, h2]
  ring

/-! ## Section 3. The sums of squares over the box -/

theorem sq_lineSum_le {r : ℕ} {i : Fin 4} (g : SiteZ4 → ℝ) {x : SiteZ4} (hx : x ∈ boxZ4 r) :
    lineSum r i g x ^ 2 ≤ spanLength r * throughLine r i (fun y ↦ g y ^ 2) x := by
  have hxi : x i ∈ interval r := (Fintype.mem_piFinset.mp hx) i
  have hsub : Finset.Ico (-(r : ℤ)) (x i) ⊆ interval r := fun a ha ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp ha).1,
      ((Finset.mem_Ico.mp ha).2.trans_le (Finset.mem_Icc.mp hxi).2).le⟩
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico (-(r : ℤ)) (x i))
    (f := fun a ↦ g (Function.update x i a))
  have h2 : ((Finset.Ico (-(r : ℤ)) (x i)).card : ℝ) ≤ spanLength r := by
    rw [← card_interval]
    exact_mod_cast Finset.card_le_card hsub
  have h3 : ∑ a ∈ Finset.Ico (-(r : ℤ)) (x i), g (Function.update x i a) ^ 2 ≤
      throughLine r i (fun y ↦ g y ^ 2) x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ a ∈ Finset.Ico (-(r : ℤ)) (x i), g (Function.update x i a) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact h1.trans (mul_le_mul h2 h3 h4 (spanLength_pos r).le)

theorem sum_sq_lineSum_le (r : ℕ) (i : Fin 4) (g : SiteZ4 → ℝ) :
    ∑ x ∈ boxZ4 r, lineSum r i g x ^ 2 ≤ spanLength r ^ 2 * ∑ x ∈ boxZ4 r, g x ^ 2 := by
  calc ∑ x ∈ boxZ4 r, lineSum r i g x ^ 2
      ≤ ∑ x ∈ boxZ4 r, spanLength r * throughLine r i (fun y ↦ g y ^ 2) x :=
        Finset.sum_le_sum fun x hx ↦ sq_lineSum_le g hx
    _ = spanLength r ^ 2 * ∑ x ∈ boxZ4 r, g x ^ 2 := by
        rw [← Finset.mul_sum, line_total]
        ring

theorem sq_lineAvg_le (r : ℕ) (i : Fin 4) (g : SiteZ4 → ℝ) (x : SiteZ4) :
    lineAvg r i g x ^ 2 ≤ (spanLength r)⁻¹ * throughLine r i (fun y ↦ g y ^ 2) x := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := interval r)
    (f := fun a ↦ g (Function.update x i a))
  rw [card_interval] at h1
  have hS := spanLength_pos r
  have h2 : ((spanLength r)⁻¹) ^ 2 * (throughLine r i g x) ^ 2 ≤
      ((spanLength r)⁻¹) ^ 2 * (spanLength r * throughLine r i (fun y ↦ g y ^ 2) x) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  unfold lineAvg
  rw [mul_pow]
  refine h2.trans (le_of_eq ?_)
  calc ((spanLength r)⁻¹) ^ 2 * (spanLength r * throughLine r i (fun y ↦ g y ^ 2) x)
      = (spanLength r)⁻¹ * ((spanLength r)⁻¹ * spanLength r) *
          throughLine r i (fun y ↦ g y ^ 2) x := by ring
    _ = (spanLength r)⁻¹ * throughLine r i (fun y ↦ g y ^ 2) x := by
        rw [inv_mul_cancel₀ hS.ne', mul_one]

theorem sum_sq_lineAvg_le (r : ℕ) (i : Fin 4) (g : SiteZ4 → ℝ) :
    ∑ x ∈ boxZ4 r, lineAvg r i g x ^ 2 ≤ ∑ x ∈ boxZ4 r, g x ^ 2 := by
  calc ∑ x ∈ boxZ4 r, lineAvg r i g x ^ 2
      ≤ ∑ x ∈ boxZ4 r, (spanLength r)⁻¹ * throughLine r i (fun y ↦ g y ^ 2) x :=
        Finset.sum_le_sum fun x _ ↦ sq_lineAvg_le r i g x
    _ = ∑ x ∈ boxZ4 r, g x ^ 2 := by
        rw [← Finset.mul_sum, line_total, ← mul_assoc,
          inv_mul_cancel₀ (spanLength_pos r).ne', one_mul]

/-- **THE PRIMITIVE COSTS ONE SIDE**: the sum of its squares over the box is at most four times the
    square of the side times the sum of the squares of the function. -/
theorem sum_sq_prim_le (r : ℕ) (i : Fin 4) (g : SiteZ4 → ℝ) :
    ∑ x ∈ boxZ4 r, prim r i g x ^ 2 ≤ 4 * spanLength r ^ 2 * ∑ x ∈ boxZ4 r, g x ^ 2 := by
  have h1 := sum_sq_lineSum_le r i g
  have h2 := (sum_sq_lineAvg_le r i (lineSum r i g)).trans h1
  calc ∑ x ∈ boxZ4 r, prim r i g x ^ 2
      ≤ ∑ x ∈ boxZ4 r, (2 * lineSum r i g x ^ 2 + 2 * lineAvg r i (lineSum r i g) x ^ 2) :=
        Finset.sum_le_sum fun x _ ↦ by
          unfold prim
          nlinarith [sq_nonneg (lineSum r i g x + lineAvg r i (lineSum r i g) x)]
    _ = 2 * ∑ x ∈ boxZ4 r, lineSum r i g x ^ 2 +
          2 * ∑ x ∈ boxZ4 r, lineAvg r i (lineSum r i g) x ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * spanLength r ^ 2 * ∑ x ∈ boxZ4 r, g x ^ 2 := by linarith

/-! ## Section 4. The potential of a closed family on the box -/

/-- The component of the potential along the axis `1`. -/
def pot1 (r : ℕ) (G : Fin 4 → Fin 4 → SiteZ4 → ℝ) : SiteZ4 → ℝ := prim r 0 (G 0 1)

/-- The component of the potential along the axis `2`. -/
def pot2 (r : ℕ) (G : Fin 4 → Fin 4 → SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  prim r 0 (G 0 2) x + lineAvg r 0 (prim r 1 (G 1 2)) x

/-- The component of the potential along the axis `3`. -/
def pot3 (r : ℕ) (G : Fin 4 → Fin 4 → SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  prim r 0 (G 0 3) x + lineAvg r 0 (prim r 1 (G 1 3)) x +
    lineAvg r 0 (lineAvg r 1 (prim r 2 (G 2 3))) x

/-- **THE POTENTIAL** of a family `G` on the box of the radius `r`: no component along the axis
    `0`, and along each other axis the primitives along the axes before it, each averaged over the
    axes before its own. -/
def pot (r : ℕ) (G : Fin 4 → Fin 4 → SiteZ4 → ℝ) (x : SiteZ4) (j : Fin 4) : ℝ :=
  ![0, pot1 r G x, pot2 r G x, pot3 r G x] j

variable {r : ℕ} {G : Fin 4 → Fin 4 → SiteZ4 → ℝ} {x : SiteZ4}

theorem curl01 (hx : -(r : ℤ) ≤ x 0) : fieldStrengthZ4 (pot r G) 0 1 x = G 0 1 x := by
  change fwdDiffZ4 0 (prim r 0 (G 0 1)) x - fwdDiffZ4 1 (fun _ ↦ (0 : ℝ)) x = G 0 1 x
  rw [fwdDiff_zero, sub_zero]
  exact fwdDiff_prim_same (G 0 1) hx

theorem curl02 (hx : -(r : ℤ) ≤ x 0) : fieldStrengthZ4 (pot r G) 0 2 x = G 0 2 x := by
  change fwdDiffZ4 0 (fun y ↦ prim r 0 (G 0 2) y + lineAvg r 0 (prim r 1 (G 1 2)) y) x -
    fwdDiffZ4 2 (fun _ ↦ (0 : ℝ)) x = G 0 2 x
  rw [fwdDiff_zero, sub_zero, fwdDiff_add, fwdDiff_prim_same (G 0 2) hx, fwdDiff_lineAvg_same,
    add_zero]

theorem curl03 (hx : -(r : ℤ) ≤ x 0) : fieldStrengthZ4 (pot r G) 0 3 x = G 0 3 x := by
  change fwdDiffZ4 0 (fun y ↦ prim r 0 (G 0 3) y + lineAvg r 0 (prim r 1 (G 1 3)) y +
    lineAvg r 0 (lineAvg r 1 (prim r 2 (G 2 3))) y) x -
      fwdDiffZ4 3 (fun _ ↦ (0 : ℝ)) x = G 0 3 x
  rw [fwdDiff_zero, sub_zero, fwdDiff_add, fwdDiff_add, fwdDiff_prim_same (G 0 3) hx,
    fwdDiff_lineAvg_same, fwdDiff_lineAvg_same, add_zero, add_zero]

theorem fwdDiff_skew (hsk : ∀ (i j : Fin 4) (y : SiteZ4), G j i y = -G i j y) (k i j : Fin 4)
    (y : SiteZ4) : fwdDiffZ4 k (G j i) y = -fwdDiffZ4 k (G i j) y := by
  unfold fwdDiffZ4
  rw [hsk i j, hsk i j]
  ring

/-- The closedness of the family on a cube of the box, solved for the difference along the first
    axis of the cube. -/
theorem closed_eq (hsk : ∀ (i j : Fin 4) (y : SiteZ4), G j i y = -G i j y)
    (hcl : ∀ (k i j : Fin 4) (y : SiteZ4), y ∈ boxZ4 r → y k < r → y i < r → y j < r →
      bianchiDefectZ4 G k i j y = 0)
    {k i j : Fin 4} {y : SiteZ4} (hy : y ∈ boxZ4 r) (hk : y k < r) (hi : y i < r)
    (hj : y j < r) :
    fwdDiffZ4 i (G k j) y - fwdDiffZ4 j (G k i) y = fwdDiffZ4 k (G i j) y := by
  have h := hcl k i j y hy hk hi hj
  unfold bianchiDefectZ4 at h
  rw [fwdDiff_skew hsk i k j y] at h
  linarith

/-- **THE PRIMITIVE ALONG AN AXIS OF A CLOSED FAMILY.** For the axes `i`, `j` other than `k`, the
    primitives along `k` of the two differences of the components with `k` are the component
    `G i j` less its mean along `k`. -/
theorem prim_closed (hsk : ∀ (i j : Fin 4) (y : SiteZ4), G j i y = -G i j y)
    (hcl : ∀ (k i j : Fin 4) (y : SiteZ4), y ∈ boxZ4 r → y k < r → y i < r → y j < r →
      bianchiDefectZ4 G k i j y = 0)
    {k i j : Fin 4} (hki : i ≠ k) (hkj : j ≠ k) (hx : x ∈ boxZ4 r) (hi : x i < r)
    (hj : x j < r) :
    prim r k (fwdDiffZ4 i (G k j)) x - prim r k (fwdDiffZ4 j (G k i)) x =
      G i j x - lineAvg r k (G i j) x := by
  have hxk : x k ∈ interval r := (Fintype.mem_piFinset.mp hx) k
  rw [← prim_sub, ← prim_fwdDiff (G i j) (Finset.mem_Icc.mp hxk).1]
  refine prim_congr (Finset.mem_Icc.mp hxk).2 fun a ha ↦ ?_
  have ha' : a ∈ interval r := Finset.mem_Icc.mpr
    ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.le⟩
  refine closed_eq hsk hcl (updated hx k ha') ?_ ?_ ?_
  · rw [Function.update_self]
    exact (Finset.mem_Ico.mp ha).2
  · rw [Function.update_of_ne hki]
    exact hi
  · rw [Function.update_of_ne hkj]
    exact hj

theorem lineAvg_zero (r : ℕ) (i : Fin 4) (x : SiteZ4) : lineAvg r i (fun _ ↦ (0 : ℝ)) x = 0 := by
  simp only [lineAvg, throughLine, Finset.sum_const_zero, mul_zero]

theorem curl12 (hsk : ∀ (i j : Fin 4) (y : SiteZ4), G j i y = -G i j y)
    (hcl : ∀ (k i j : Fin 4) (y : SiteZ4), y ∈ boxZ4 r → y k < r → y i < r → y j < r →
      bianchiDefectZ4 G k i j y = 0)
    (hx : x ∈ boxZ4 r) (h1 : x 1 < r) (h2 : x 2 < r) :
    fieldStrengthZ4 (pot r G) 1 2 x = G 1 2 x := by
  have hx1 : -(r : ℤ) ≤ x 1 := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) 1)).1
  have hA : lineAvg r 0 (fwdDiffZ4 1 (prim r 1 (G 1 2))) x = lineAvg r 0 (G 1 2) x :=
    lineAvg_congr fun a _ ↦ fwdDiff_prim_same (G 1 2) (by
      rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
      exact hx1)
  have hB := prim_closed hsk hcl (k := 0) (i := 1) (j := 2) (by decide) (by decide) hx h1 h2
  change fwdDiffZ4 1 (fun y ↦ prim r 0 (G 0 2) y + lineAvg r 0 (prim r 1 (G 1 2)) y) x -
    fwdDiffZ4 2 (prim r 0 (G 0 1)) x = G 1 2 x
  rw [fwdDiff_add, fwdDiff_prim_ne (by decide : (1 : Fin 4) ≠ 0),
    fwdDiff_lineAvg_ne (by decide : (1 : Fin 4) ≠ 0),
    fwdDiff_prim_ne (by decide : (2 : Fin 4) ≠ 0), hA]
  linarith

theorem curl13 (hsk : ∀ (i j : Fin 4) (y : SiteZ4), G j i y = -G i j y)
    (hcl : ∀ (k i j : Fin 4) (y : SiteZ4), y ∈ boxZ4 r → y k < r → y i < r → y j < r →
      bianchiDefectZ4 G k i j y = 0)
    (hx : x ∈ boxZ4 r) (h1 : x 1 < r) (h3 : x 3 < r) :
    fieldStrengthZ4 (pot r G) 1 3 x = G 1 3 x := by
  have hx1 : -(r : ℤ) ≤ x 1 := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) 1)).1
  have hA : lineAvg r 0 (fwdDiffZ4 1 (prim r 1 (G 1 3))) x = lineAvg r 0 (G 1 3) x :=
    lineAvg_congr fun a _ ↦ fwdDiff_prim_same (G 1 3) (by
      rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
      exact hx1)
  have hZ : lineAvg r 0 (fwdDiffZ4 1 (lineAvg r 1 (prim r 2 (G 2 3)))) x = 0 := by
    have e : fwdDiffZ4 1 (lineAvg r 1 (prim r 2 (G 2 3))) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ fwdDiff_lineAvg_same r 1 _ y
    rw [e, lineAvg_zero]
  have hB := prim_closed hsk hcl (k := 0) (i := 1) (j := 3) (by decide) (by decide) hx h1 h3
  change fwdDiffZ4 1 (fun y ↦ prim r 0 (G 0 3) y + lineAvg r 0 (prim r 1 (G 1 3)) y +
    lineAvg r 0 (lineAvg r 1 (prim r 2 (G 2 3))) y) x -
      fwdDiffZ4 3 (prim r 0 (G 0 1)) x = G 1 3 x
  rw [fwdDiff_add, fwdDiff_add, fwdDiff_prim_ne (by decide : (1 : Fin 4) ≠ 0),
    fwdDiff_lineAvg_ne (by decide : (1 : Fin 4) ≠ 0),
    fwdDiff_lineAvg_ne (by decide : (1 : Fin 4) ≠ 0),
    fwdDiff_prim_ne (by decide : (3 : Fin 4) ≠ 0), hA, hZ]
  linarith

theorem curl23 (hsk : ∀ (i j : Fin 4) (y : SiteZ4), G j i y = -G i j y)
    (hcl : ∀ (k i j : Fin 4) (y : SiteZ4), y ∈ boxZ4 r → y k < r → y i < r → y j < r →
      bianchiDefectZ4 G k i j y = 0)
    (hx : x ∈ boxZ4 r) (h2 : x 2 < r) (h3 : x 3 < r) :
    fieldStrengthZ4 (pot r G) 2 3 x = G 2 3 x := by
  have hx2 : -(r : ℤ) ≤ x 2 := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) 2)).1
  have hB := prim_closed hsk hcl (k := 0) (i := 2) (j := 3) (by decide) (by decide) hx h2 h3
  have hC : lineAvg r 0 (fwdDiffZ4 2 (lineAvg r 1 (prim r 2 (G 2 3)))) x =
      lineAvg r 0 (lineAvg r 1 (G 2 3)) x :=
    lineAvg_congr fun c _ ↦ by
      rw [fwdDiff_lineAvg_ne (by decide : (2 : Fin 4) ≠ 1)]
      exact lineAvg_congr fun b _ ↦ fwdDiff_prim_same (G 2 3) (by
        rw [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
        exact hx2)
  have hD : lineAvg r 0 (fwdDiffZ4 2 (prim r 1 (G 1 3))) x -
      lineAvg r 0 (fwdDiffZ4 3 (prim r 1 (G 1 2))) x =
        lineAvg r 0 (G 2 3) x - lineAvg r 0 (lineAvg r 1 (G 2 3)) x := by
    rw [← lineAvg_sub, ← lineAvg_sub]
    refine lineAvg_congr fun c hc ↦ ?_
    have hz := prim_closed hsk hcl (k := 1) (i := 2) (j := 3) (x := Function.update x 0 c)
      (by decide) (by decide) (updated hx 0 hc)
      (by rw [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]; exact h2)
      (by rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]; exact h3)
    change fwdDiffZ4 2 (prim r 1 (G 1 3)) (Function.update x 0 c) -
      fwdDiffZ4 3 (prim r 1 (G 1 2)) (Function.update x 0 c) =
        G 2 3 (Function.update x 0 c) - lineAvg r 1 (G 2 3) (Function.update x 0 c)
    rw [fwdDiff_prim_ne (by decide : (2 : Fin 4) ≠ 1),
      fwdDiff_prim_ne (by decide : (3 : Fin 4) ≠ 1)]
    exact hz
  change fwdDiffZ4 2 (fun y ↦ prim r 0 (G 0 3) y + lineAvg r 0 (prim r 1 (G 1 3)) y +
    lineAvg r 0 (lineAvg r 1 (prim r 2 (G 2 3))) y) x -
      fwdDiffZ4 3 (fun y ↦ prim r 0 (G 0 2) y + lineAvg r 0 (prim r 1 (G 1 2)) y) x = G 2 3 x
  rw [fwdDiff_add, fwdDiff_add, fwdDiff_add, fwdDiff_prim_ne (by decide : (2 : Fin 4) ≠ 0),
    fwdDiff_lineAvg_ne (by decide : (2 : Fin 4) ≠ 0),
    fwdDiff_lineAvg_ne (by decide : (2 : Fin 4) ≠ 0),
    fwdDiff_prim_ne (by decide : (3 : Fin 4) ≠ 0),
    fwdDiff_lineAvg_ne (by decide : (3 : Fin 4) ≠ 0), hC]
  linarith

/-- **THE POTENTIAL HAS THE CURL `G` ON THE FACES OF THE BOX.** For a skew family `G` that is closed
    on the cubes of the box of the radius `r`, at every face with all corners in the box the field
    strength of the potential is the component of `G`. -/
theorem fieldStrength_pot (hsk : ∀ (i j : Fin 4) (y : SiteZ4), G j i y = -G i j y)
    (hcl : ∀ (k i j : Fin 4) (y : SiteZ4), y ∈ boxZ4 r → y k < r → y i < r → y j < r →
      bianchiDefectZ4 G k i j y = 0)
    (hx : x ∈ boxZ4 r) (i j : Fin 4) (hij : i < j) (hi : x i < r) (hj : x j < r) :
    fieldStrengthZ4 (pot r G) i j x = G i j x := by
  have hlow : -(r : ℤ) ≤ x 0 := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) 0)).1
  have key : ∀ a b : Fin 4, a < b → (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by decide
  rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact curl01 hlow
  · exact curl02 hlow
  · exact curl03 hlow
  · exact curl12 hsk hcl hx hi hj
  · exact curl13 hsk hcl hx hi hj
  · exact curl23 hsk hcl hx hi hj

/-! ## Section 5. The norm of the potential -/

theorem sum_plane (f : Fin 4 → Fin 4 → ℝ) :
    ∑ p : Plane, f p.1.1 p.1.2 = f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  have h1 : ∑ p : Plane, f p.1.1 p.1.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin 4 × Fin 4 ↦ q.1 < q.2), f q.1 q.2 :=
    (Finset.sum_subtype _ (fun q ↦ by
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ q)) fun q : Fin 4 × Fin 4 ↦ f q.1 q.2).symm
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  have l01 : (0 : Fin 4) < 1 := by decide
  have l02 : (0 : Fin 4) < 2 := by decide
  have l03 : (0 : Fin 4) < 3 := by decide
  have l12 : (1 : Fin 4) < 2 := by decide
  have l13 : (1 : Fin 4) < 3 := by decide
  have l23 : (2 : Fin 4) < 3 := by decide
  simp only [l01, l02, l03, l12, l13, l23, l01.not_gt, l02.not_gt, l03.not_gt, l12.not_gt,
    l13.not_gt, l23.not_gt, lt_irrefl, ite_true, ite_false]
  ring

/-- **THE NORM OF THE POTENTIAL IS OF THE ORDER OF THE SIDE.** The sum over the box of the squares
    of the potential is at most twelve times the square of the side times the sum over the box of
    the squares of the family. -/
theorem sum_sq_pot_le (r : ℕ) (G : Fin 4 → Fin 4 → SiteZ4 → ℝ) :
    ∑ x ∈ boxZ4 r, ∑ j, pot r G x j ^ 2 ≤
      12 * spanLength r ^ 2 * ∑ x ∈ boxZ4 r, ∑ p : Plane, G p.1.1 p.1.2 x ^ 2 := by
  have hb : ∀ i j : Fin 4, 0 ≤ ∑ x ∈ boxZ4 r, G i j x ^ 2 := fun i j ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL : ∑ x ∈ boxZ4 r, ∑ j, pot r G x j ^ 2 =
      ∑ x ∈ boxZ4 r, pot1 r G x ^ 2 + ∑ x ∈ boxZ4 r, pot2 r G x ^ 2 +
        ∑ x ∈ boxZ4 r, pot3 r G x ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.sum_univ_four]
    change (0 : ℝ) ^ 2 + pot1 r G x ^ 2 + pot2 r G x ^ 2 + pot3 r G x ^ 2 = _
    ring
  have hR : ∑ x ∈ boxZ4 r, ∑ p : Plane, G p.1.1 p.1.2 x ^ 2 =
      ∑ x ∈ boxZ4 r, G 0 1 x ^ 2 + ∑ x ∈ boxZ4 r, G 0 2 x ^ 2 + ∑ x ∈ boxZ4 r, G 0 3 x ^ 2 +
        ∑ x ∈ boxZ4 r, G 1 2 x ^ 2 + ∑ x ∈ boxZ4 r, G 1 3 x ^ 2 +
          ∑ x ∈ boxZ4 r, G 2 3 x ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ sum_plane fun i j ↦ G i j x ^ 2
  have h1 : ∑ x ∈ boxZ4 r, pot1 r G x ^ 2 ≤
      4 * spanLength r ^ 2 * ∑ x ∈ boxZ4 r, G 0 1 x ^ 2 := sum_sq_prim_le r 0 (G 0 1)
  have h2 : ∑ x ∈ boxZ4 r, pot2 r G x ^ 2 ≤
      8 * spanLength r ^ 2 * ∑ x ∈ boxZ4 r, G 0 2 x ^ 2 +
        8 * spanLength r ^ 2 * ∑ x ∈ boxZ4 r, G 1 2 x ^ 2 := by
    have a1 := sum_sq_prim_le r 0 (G 0 2)
    have a2 := (sum_sq_lineAvg_le r 0 (prim r 1 (G 1 2))).trans (sum_sq_prim_le r 1 (G 1 2))
    calc ∑ x ∈ boxZ4 r, pot2 r G x ^ 2
        ≤ ∑ x ∈ boxZ4 r, (2 * prim r 0 (G 0 2) x ^ 2 +
            2 * lineAvg r 0 (prim r 1 (G 1 2)) x ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ by
            unfold pot2
            nlinarith [sq_nonneg (prim r 0 (G 0 2) x - lineAvg r 0 (prim r 1 (G 1 2)) x)]
      _ = 2 * ∑ x ∈ boxZ4 r, prim r 0 (G 0 2) x ^ 2 +
            2 * ∑ x ∈ boxZ4 r, lineAvg r 0 (prim r 1 (G 1 2)) x ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by linarith
  have h3 : ∑ x ∈ boxZ4 r, pot3 r G x ^ 2 ≤
      12 * spanLength r ^ 2 * ∑ x ∈ boxZ4 r, G 0 3 x ^ 2 +
        12 * spanLength r ^ 2 * ∑ x ∈ boxZ4 r, G 1 3 x ^ 2 +
          12 * spanLength r ^ 2 * ∑ x ∈ boxZ4 r, G 2 3 x ^ 2 := by
    have a1 := sum_sq_prim_le r 0 (G 0 3)
    have a2 := (sum_sq_lineAvg_le r 0 (prim r 1 (G 1 3))).trans (sum_sq_prim_le r 1 (G 1 3))
    have a3 := ((sum_sq_lineAvg_le r 0 (lineAvg r 1 (prim r 2 (G 2 3)))).trans
      (sum_sq_lineAvg_le r 1 (prim r 2 (G 2 3)))).trans (sum_sq_prim_le r 2 (G 2 3))
    calc ∑ x ∈ boxZ4 r, pot3 r G x ^ 2
        ≤ ∑ x ∈ boxZ4 r, (3 * prim r 0 (G 0 3) x ^ 2 +
            3 * lineAvg r 0 (prim r 1 (G 1 3)) x ^ 2 +
              3 * lineAvg r 0 (lineAvg r 1 (prim r 2 (G 2 3))) x ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ by
            unfold pot3
            nlinarith [sq_nonneg (prim r 0 (G 0 3) x - lineAvg r 0 (prim r 1 (G 1 3)) x),
              sq_nonneg (prim r 0 (G 0 3) x - lineAvg r 0 (lineAvg r 1 (prim r 2 (G 2 3))) x),
              sq_nonneg (lineAvg r 0 (prim r 1 (G 1 3)) x -
                lineAvg r 0 (lineAvg r 1 (prim r 2 (G 2 3))) x)]
      _ = 3 * ∑ x ∈ boxZ4 r, prim r 0 (G 0 3) x ^ 2 +
            3 * ∑ x ∈ boxZ4 r, lineAvg r 0 (prim r 1 (G 1 3)) x ^ 2 +
              3 * ∑ x ∈ boxZ4 r, lineAvg r 0 (lineAvg r 1 (prim r 2 (G 2 3))) x ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
      _ ≤ _ := by linarith
  rw [hL, hR]
  have p1 := mul_nonneg (sq_nonneg (spanLength r)) (hb 0 1)
  have p2 := mul_nonneg (sq_nonneg (spanLength r)) (hb 0 2)
  have p3 := mul_nonneg (sq_nonneg (spanLength r)) (hb 1 2)
  linarith

end

end Aperanton.PotentialOfAClosedLatticeTwoFormOnACubeWithNormOfTheOrderOfTheSide4D
