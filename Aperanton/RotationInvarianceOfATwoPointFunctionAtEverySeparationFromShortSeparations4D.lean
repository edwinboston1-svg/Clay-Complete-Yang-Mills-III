/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib

/-!
# Rotation invariance of a two-point function at every separation, from short separations

WHAT IT BINDS. A real function `S` of a displacement `x : ι → ℝ` (`ι` finite; `Fin 4` for the
two-point function of a limit of Wilson's lattice, read in the difference of its two points);
the sum of the squares of the coordinates `sqNorm x`; the point `axisPoint i₀ t` on the axis
`i₀` at the coordinate `t`. No lattice object appears: the module imports Mathlib alone.

WHAT IT PROVES.
* `posRoot`, `posRoot_pos`, `posRoot_sq`, `analyticAt_posRoot`: the positive root of a positive
  number, written with the exponential, and its analyticity.
* `sqNorm_pos`, `sqNorm_update`, `sqNorm_eq_sq_add`, `sqNorm_axisPoint`, `axisPoint_ne_zero`,
  `continuous_sqNorm`, `continuous_axisPoint`.
* `eq_of_analytic_off_zero_of_eq_small`: two real functions analytic at every nonzero point that
  agree at the nonzero points of small square agree at every nonzero point (the identity theorem
  on each half line).
* `eq_axisPoint_of_coords_ne_zero`: THE STEP, COORDINATE BY COORDINATE. For a finite set `J` of
  coordinates: at every `x` whose coordinates in `J` are not zero and whose other coordinates
  have a sum of squares under `r₀ ^ 2`, `S x` is the value of `S` on the axis at the distance of
  `x`.
* `eq_axisPoint_of_ne_zero`: at every `x ≠ 0`, `S x` is the value of `S` on the axis at the
  distance of `x`.
* `eq_of_sqNorm_eq`: ROTATION INVARIANCE AT EVERY SEPARATION. `S x = S y` for all nonzero `x`,
  `y` with the same sum of squares. `eq_of_sqNorm_eq_four`: the same on `Fin 4 → ℝ`.
* `controlFn`, `continuous_controlFn`, `controlFn_eq_zero_of_small`,
  `analyticity_cannot_be_dropped`: THE CONTROL. A continuous function on `Fin 4 → ℝ` that meets
  `hC` and `hR` at `r₀ = 1` and takes the values `12` and `0` at two points of the same sum of
  squares `4`: without `hA` the statement is false.

FROM WHICH HYPOTHESES. Three, on `S` alone.
* `hA`: along every line parallel to a coordinate axis, `S` is analytic at every point of the
  line whose moving coordinate is not zero. For a reflection positive two-point function this is
  the analyticity, in the time, of a matrix element of the transfer semigroup between two vectors
  (a Laplace transform of a finite measure on the energies), in each direction of the lattice.
* `hC`: `S` is continuous off the origin.
* `hR`: `S x = S y` for nonzero `x`, `y` with the same sum of squares UNDER `r₀ ^ 2`.

THE DOMAIN. Every finite index type with one chosen axis, every `r₀`. In `eq_axisPoint_of_ne_zero`
and `eq_of_sqNorm_eq`, `0 < r₀`.

THE PROOF. The comparison function `x ↦ S (axisPoint i₀ (posRoot (sqNorm x)))` is analytic along
every coordinate line off the origin, because `S` is analytic along the one axis `i₀`. It agrees
with `S` where the sum of squares is under `r₀ ^ 2`. One coordinate at a time, the
identity theorem on a half line carries the agreement to every value of that coordinate; after the
last coordinate the two agree where no coordinate is zero, a dense set, and both are continuous
off the origin. No analyticity in two variables at once is used.

THE FIELD IT WORKS TOWARDS. The second conjunct of `CoverSpanningCutSetLayer2AHyp` (the midpoint
statement) at `k = 2`: that conjunct asks kernels invariant under `O(4)` at EVERY separation and
radius. With `hA` and `hC`, a two-point function that is invariant at the separations under one
`r₀` is invariant at every separation.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim in the library's form; both are owed. A probe and a
forged claim of the staged text were run before the entry (`proofplan_1219/ro/ro.probe.out`: 18
answers, each on `propext`, `Classical.choice`, `Quot.sound`; `ro.fg.out`: the claim with the
hypothesis of equal sums of squares dropped is refused).
-/

set_option autoImplicit false

namespace Aperanton.RotationInvarianceOfATwoPointFunctionAtEverySeparationFromShortSeparations4D

open Set Filter Topology

noncomputable section

/-! ## The positive root -/

/-- The positive root of a positive number, written with the exponential. -/
def posRoot (u : ℝ) : ℝ := Real.exp (Real.log u * (1 / 2))

theorem posRoot_pos (u : ℝ) : 0 < posRoot u := Real.exp_pos _

theorem posRoot_sq {u : ℝ} (hu : 0 < u) : posRoot u ^ 2 = u := by
  unfold posRoot
  rw [sq, ← Real.exp_add]
  have h : Real.log u * (1 / 2) + Real.log u * (1 / 2) = Real.log u := by ring
  rw [h, Real.exp_log hu]

theorem analyticAt_posRoot {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ posRoot u := by
  have h1 : AnalyticAt ℝ (fun z : ℝ ↦ Real.log z * (1 / 2)) u :=
    (analyticAt_log hu).mul analyticAt_const
  exact h1.rexp'

/-! ## The identity theorem on the two half lines -/

/-- Two real functions analytic at every nonzero point that agree at the nonzero points of
    square under `δ` agree at every nonzero point. -/
theorem eq_of_analytic_off_zero_of_eq_small {g h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : AnalyticOnNhd ℝ g {0}ᶜ) (hh : AnalyticOnNhd ℝ h {0}ᶜ)
    (hsmall : ∀ s : ℝ, s ≠ 0 → s ^ 2 < δ → g s = h s) {s : ℝ} (hs : s ≠ 0) : g s = h s := by
  have hm : 0 < min 1 δ := lt_min one_pos hδ
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hgU : AnalyticOnNhd ℝ g (Iio 0) := hg.mono fun u hu ↦ ne_of_lt hu
    have hhU : AnalyticOnNhd ℝ h (Iio 0) := hh.mono fun u hu ↦ ne_of_lt hu
    have hz : -(min 1 δ / 2) ∈ Iio (0 : ℝ) := by
      simp only [mem_Iio]
      linarith
    have hV : Ioo (-(min 1 δ)) 0 ∈ 𝓝 (-(min 1 δ / 2)) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hev : g =ᶠ[𝓝 (-(min 1 δ / 2))] h := by
      filter_upwards [hV] with u hu
      have h1 : -u < min 1 δ := by linarith [hu.1]
      have h2 : 0 < -u := by linarith [hu.2]
      have h3 : -u < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
      have h4 : -u < δ := lt_of_lt_of_le h1 (min_le_right _ _)
      refine hsmall u (ne_of_lt hu.2) ?_
      nlinarith [mul_pos h2 (by linarith : (0 : ℝ) < 1 + u)]
    exact hgU.eqOn_of_preconnected_of_eventuallyEq hhU isPreconnected_Iio hz hev hneg
  · have hgU : AnalyticOnNhd ℝ g (Ioi 0) := hg.mono fun u hu ↦ ne_of_gt hu
    have hhU : AnalyticOnNhd ℝ h (Ioi 0) := hh.mono fun u hu ↦ ne_of_gt hu
    have hz : min 1 δ / 2 ∈ Ioi (0 : ℝ) := by
      simp only [mem_Ioi]
      linarith
    have hV : Ioo 0 (min 1 δ) ∈ 𝓝 (min 1 δ / 2) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hev : g =ᶠ[𝓝 (min 1 δ / 2)] h := by
      filter_upwards [hV] with u hu
      have h1 : u < min 1 δ := hu.2
      have h2 : 0 < u := hu.1
      have h3 : u < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
      have h4 : u < δ := lt_of_lt_of_le h1 (min_le_right _ _)
      refine hsmall u (ne_of_gt h2) ?_
      nlinarith [mul_pos h2 (by linarith : (0 : ℝ) < 1 - u)]
    exact hgU.eqOn_of_preconnected_of_eventuallyEq hhU isPreconnected_Ioi hz hev hpos

/-! ## The sum of squares and the axis -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of the squares of the coordinates. -/
def sqNorm (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The point on the axis `i₀` at the coordinate `t`. -/
def axisPoint (i₀ : ι) (t : ℝ) : ι → ℝ := Function.update (0 : ι → ℝ) i₀ t

omit [DecidableEq ι] in
theorem sqNorm_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < sqNorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  have h1 : x i ^ 2 ≤ sqNorm x :=
    Finset.single_le_sum (f := fun k ↦ x k ^ 2) (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)
  have h2 : 0 < x i ^ 2 := lt_of_le_of_ne (sq_nonneg (x i)) (Ne.symm (pow_ne_zero 2 hi'))
  exact lt_of_lt_of_le h2 h1

theorem sqNorm_update (x : ι → ℝ) (j : ι) (s : ℝ) :
    sqNorm (Function.update x j s) = s ^ 2 + ∑ i ∈ Finset.univ.erase j, x i ^ 2 := by
  unfold sqNorm
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Function.update x j s i ^ 2)
    (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem sqNorm_eq_sq_add (x : ι → ℝ) (j : ι) :
    sqNorm x = x j ^ 2 + ∑ i ∈ Finset.univ.erase j, x i ^ 2 := by
  have h := sqNorm_update x j (x j)
  rwa [Function.update_eq_self] at h

theorem sqNorm_axisPoint (i₀ : ι) (t : ℝ) : sqNorm (axisPoint i₀ t) = t ^ 2 := by
  unfold axisPoint
  rw [sqNorm_update]
  simp

omit [Fintype ι] in
theorem axisPoint_ne_zero (i₀ : ι) {t : ℝ} (ht : t ≠ 0) : axisPoint i₀ t ≠ 0 := by
  intro h
  have h' : axisPoint i₀ t i₀ = 0 := congrFun h i₀
  unfold axisPoint at h'
  rw [Function.update_self] at h'
  exact ht h'

omit [DecidableEq ι] in
theorem continuous_sqNorm : Continuous (sqNorm : (ι → ℝ) → ℝ) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2

omit [Fintype ι] in
theorem continuous_axisPoint (i₀ : ι) : Continuous (axisPoint (ι := ι) i₀) :=
  continuous_const.update i₀ continuous_id

/-! ## The step, coordinate by coordinate -/

/-- **The step, coordinate by coordinate.** For a finite set `J` of coordinates: at every `x`
    whose coordinates in `J` are not zero and whose other coordinates have a sum of squares
    under `r₀ ^ 2`, `S x` is the value of `S` on the axis `i₀` at the distance of `x`. -/
theorem eq_axisPoint_of_coords_ne_zero (i₀ : ι) {S : (ι → ℝ) → ℝ} {r₀ : ℝ}
    (hA : ∀ (j : ι) (x : ι → ℝ),
      AnalyticOnNhd ℝ (fun s : ℝ ↦ S (Function.update x j s)) {0}ᶜ)
    (hR : ∀ x y : ι → ℝ, x ≠ 0 → y ≠ 0 → sqNorm x = sqNorm y → sqNorm x < r₀ ^ 2 → S x = S y)
    (J : Finset ι) :
    ∀ x : ι → ℝ, x ≠ 0 → (∀ i ∈ J, x i ≠ 0) → ∑ i ∈ Jᶜ, x i ^ 2 < r₀ ^ 2 →
      S x = S (axisPoint i₀ (posRoot (sqNorm x))) := by
  induction J using Finset.induction_on with
  | empty =>
    intro x hx _ hsmall
    have hq : 0 < sqNorm x := sqNorm_pos hx
    have hsm : sqNorm x < r₀ ^ 2 := by
      rw [Finset.compl_empty] at hsmall
      exact hsmall
    refine hR x _ hx (axisPoint_ne_zero i₀ (posRoot_pos _).ne') ?_ hsm
    rw [sqNorm_axisPoint, posRoot_sq hq]
  | insert j J hj ih =>
    intro x hx hne hsmall
    have hxj : x j ≠ 0 := hne j (Finset.mem_insert_self j J)
    have hc : 0 ≤ ∑ i ∈ Finset.univ.erase j, x i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
    -- the two functions of the coordinate `j`
    have hg : AnalyticOnNhd ℝ (fun s : ℝ ↦ S (Function.update x j s)) {0}ᶜ := hA j x
    have hh : AnalyticOnNhd ℝ (fun s : ℝ ↦
        S (axisPoint i₀ (posRoot (s ^ 2 + ∑ i ∈ Finset.univ.erase j, x i ^ 2)))) {0}ᶜ := by
      intro s hs
      have hs0 : s ≠ 0 := hs
      have hs2 : 0 < s ^ 2 := lt_of_le_of_ne (sq_nonneg s) (Ne.symm (pow_ne_zero 2 hs0))
      have hpos : 0 < s ^ 2 + ∑ i ∈ Finset.univ.erase j, x i ^ 2 := by linarith
      have hin : AnalyticAt ℝ (fun u : ℝ ↦ u ^ 2 + ∑ i ∈ Finset.univ.erase j, x i ^ 2) s := by
        fun_prop
      have hmid := (analyticAt_posRoot hpos).comp_of_eq hin rfl
      have hout : AnalyticAt ℝ (fun t : ℝ ↦ S (Function.update (0 : ι → ℝ) i₀ t))
          (posRoot (s ^ 2 + ∑ i ∈ Finset.univ.erase j, x i ^ 2)) :=
        hA i₀ 0 _ (posRoot_pos _).ne'
      exact hout.comp_of_eq hmid rfl
    -- they agree at the small nonzero values of the coordinate
    have hδ : 0 < r₀ ^ 2 - ∑ i ∈ (insert j J)ᶜ, x i ^ 2 := by linarith
    have hsmall' : ∀ s : ℝ, s ≠ 0 → s ^ 2 < r₀ ^ 2 - ∑ i ∈ (insert j J)ᶜ, x i ^ 2 →
        S (Function.update x j s) =
          S (axisPoint i₀ (posRoot (s ^ 2 + ∑ i ∈ Finset.univ.erase j, x i ^ 2))) := by
      intro s hs hlt
      have hy0 : Function.update x j s ≠ 0 := by
        intro h
        have h' : Function.update x j s j = 0 := congrFun h j
        rw [Function.update_self] at h'
        exact hs h'
      have hyJ : ∀ i ∈ J, Function.update x j s i ≠ 0 := by
        intro i hi
        have hij : i ≠ j := fun hij ↦ hj (hij ▸ hi)
        rw [Function.update_of_ne hij]
        exact hne i (Finset.mem_insert_of_mem hi)
      have hsum : ∑ i ∈ Jᶜ, Function.update x j s i ^ 2 =
          s ^ 2 + ∑ i ∈ (insert j J)ᶜ, x i ^ 2 := by
        rw [← Finset.add_sum_erase Jᶜ (fun i ↦ Function.update x j s i ^ 2)
          (Finset.mem_compl.mpr hj), Finset.compl_insert]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hlt' : ∑ i ∈ Jᶜ, Function.update x j s i ^ 2 < r₀ ^ 2 := by
        rw [hsum]
        linarith
      rw [ih (Function.update x j s) hy0 hyJ hlt', sqNorm_update]
    have key' : S (Function.update x j (x j)) =
        S (axisPoint i₀ (posRoot (x j ^ 2 + ∑ i ∈ Finset.univ.erase j, x i ^ 2))) :=
      eq_of_analytic_off_zero_of_eq_small hδ hg hh hsmall' hxj
    rw [Function.update_eq_self] at key'
    rw [key', ← sqNorm_eq_sq_add]

/-! ## Every nonzero point -/

/-- At every `x ≠ 0`, `S x` is the value of `S` on the axis `i₀` at the distance of `x`. -/
theorem eq_axisPoint_of_ne_zero (i₀ : ι) {S : (ι → ℝ) → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hA : ∀ (j : ι) (x : ι → ℝ),
      AnalyticOnNhd ℝ (fun s : ℝ ↦ S (Function.update x j s)) {0}ᶜ)
    (hC : ContinuousOn S {x | x ≠ 0})
    (hR : ∀ x y : ι → ℝ, x ≠ 0 → y ≠ 0 → sqNorm x = sqNorm y → sqNorm x < r₀ ^ 2 → S x = S y)
    {x : ι → ℝ} (hx : x ≠ 0) : S x = S (axisPoint i₀ (posRoot (sqNorm x))) := by
  -- where no coordinate is zero
  have hgen : ∀ y : ι → ℝ, (∀ i, y i ≠ 0) → S y = S (axisPoint i₀ (posRoot (sqNorm y))) := by
    intro y hy
    have hy0 : y ≠ 0 := fun h ↦ hy i₀ (by rw [h]; rfl)
    refine eq_axisPoint_of_coords_ne_zero i₀ hA hR Finset.univ y hy0 (fun i _ ↦ hy i) ?_
    rw [Finset.compl_univ, Finset.sum_empty]
    positivity
  -- that set is dense
  have hdense : Dense {y : ι → ℝ | ∀ i, y i ≠ 0} := by
    have h := dense_pi (ι := ι) (α := fun _ ↦ ℝ) (s := fun _ ↦ ({0}ᶜ : Set ℝ)) Set.univ
      (fun i _ ↦ dense_compl_singleton (0 : ℝ))
    have he : (Set.univ.pi fun _ : ι ↦ ({0}ᶜ : Set ℝ)) = {y : ι → ℝ | ∀ i, y i ≠ 0} := by
      ext y
      simp [Set.mem_pi]
    rwa [he] at h
  -- both sides are continuous at `x`
  have hq : 0 < sqNorm x := sqNorm_pos hx
  have hS : ContinuousAt S x := hC.continuousAt (isOpen_ne.mem_nhds hx)
  have h1 : ContinuousAt (fun y : ι → ℝ ↦ sqNorm y) x := continuous_sqNorm.continuousAt
  have h2 : ContinuousAt posRoot (sqNorm x) := (analyticAt_posRoot hq).continuousAt
  have h3 : ContinuousAt (axisPoint (ι := ι) i₀) (posRoot (sqNorm x)) :=
    (continuous_axisPoint i₀).continuousAt
  have h4 : ContinuousAt S (axisPoint i₀ (posRoot (sqNorm x))) :=
    hC.continuousAt (isOpen_ne.mem_nhds (axisPoint_ne_zero i₀ (posRoot_pos _).ne'))
  have h21 : ContinuousAt (fun y : ι → ℝ ↦ posRoot (sqNorm y)) x := h2.comp_of_eq h1 rfl
  have h321 : ContinuousAt (fun y : ι → ℝ ↦ axisPoint i₀ (posRoot (sqNorm y))) x :=
    h3.comp_of_eq h21 rfl
  have hΦ : ContinuousAt (fun y : ι → ℝ ↦ S (axisPoint i₀ (posRoot (sqNorm y)))) x :=
    h4.comp_of_eq h321 rfl
  have hfreq : ∃ᶠ y in 𝓝 x, S y = S (axisPoint i₀ (posRoot (sqNorm y))) :=
    (mem_closure_iff_frequently.mp (hdense x)).mono fun y hy ↦ hgen y hy
  exact tendsto_nhds_unique_of_frequently_eq hS hΦ hfreq

/-- **Rotation invariance at every separation.** A real function of a displacement that is
    analytic along every coordinate line off the zero of the moving coordinate, continuous off
    the origin, and equal at any two nonzero points of the same sum of squares under `r₀ ^ 2`,
    is equal at any two nonzero points of the same sum of squares. -/
theorem eq_of_sqNorm_eq (i₀ : ι) {S : (ι → ℝ) → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hA : ∀ (j : ι) (x : ι → ℝ),
      AnalyticOnNhd ℝ (fun s : ℝ ↦ S (Function.update x j s)) {0}ᶜ)
    (hC : ContinuousOn S {x | x ≠ 0})
    (hR : ∀ x y : ι → ℝ, x ≠ 0 → y ≠ 0 → sqNorm x = sqNorm y → sqNorm x < r₀ ^ 2 → S x = S y)
    {x y : ι → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : sqNorm x = sqNorm y) : S x = S y := by
  rw [eq_axisPoint_of_ne_zero i₀ hr₀ hA hC hR hx, eq_axisPoint_of_ne_zero i₀ hr₀ hA hC hR hy, hxy]

/-- The statement in four dimensions, on the axis `0`. -/
theorem eq_of_sqNorm_eq_four {S : (Fin 4 → ℝ) → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hA : ∀ (j : Fin 4) (x : Fin 4 → ℝ),
      AnalyticOnNhd ℝ (fun s : ℝ ↦ S (Function.update x j s)) {0}ᶜ)
    (hC : ContinuousOn S {x | x ≠ 0})
    (hR : ∀ x y : Fin 4 → ℝ, x ≠ 0 → y ≠ 0 → sqNorm x = sqNorm y → sqNorm x < r₀ ^ 2 →
      S x = S y)
    {x y : Fin 4 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : sqNorm x = sqNorm y) : S x = S y :=
  eq_of_sqNorm_eq 0 hr₀ hA hC hR hx hy hxy

/-! ## The control: without `hA` the statement is false -/

/-- The control: zero where the sum of squares is under `1`, and beyond it the excess of the sum
    of squares over `1` times the square of the coordinate `0`. -/
def controlFn (x : Fin 4 → ℝ) : ℝ := max 0 (sqNorm x - 1) * x 0 ^ 2

theorem continuous_controlFn : Continuous controlFn :=
  (continuous_const.max (continuous_sqNorm.sub continuous_const)).mul
    ((continuous_apply 0).pow 2)

theorem controlFn_eq_zero_of_small {x : Fin 4 → ℝ} (hx : sqNorm x < 1) : controlFn x = 0 := by
  unfold controlFn
  rw [max_eq_left (by linarith), zero_mul]

/-- **The control.** `controlFn` is continuous and equal at any two points of the same sum of
    squares under `1 ^ 2`, and it takes different values at two points of the same sum of
    squares `4`: the conclusion of `eq_of_sqNorm_eq_four` does not follow from `hC` and `hR`. -/
theorem analyticity_cannot_be_dropped :
    ContinuousOn controlFn {x | x ≠ 0} ∧
    (∀ x y : Fin 4 → ℝ, x ≠ 0 → y ≠ 0 → sqNorm x = sqNorm y → sqNorm x < (1 : ℝ) ^ 2 →
      controlFn x = controlFn y) ∧
    axisPoint (0 : Fin 4) 2 ≠ 0 ∧ axisPoint (1 : Fin 4) 2 ≠ 0 ∧
    sqNorm (axisPoint (0 : Fin 4) 2) = sqNorm (axisPoint (1 : Fin 4) 2) ∧
    controlFn (axisPoint (0 : Fin 4) 2) ≠ controlFn (axisPoint (1 : Fin 4) 2) := by
  refine ⟨continuous_controlFn.continuousOn, ?_, axisPoint_ne_zero 0 two_ne_zero,
    axisPoint_ne_zero 1 two_ne_zero, ?_, ?_⟩
  · intro x y _ _ hxy hx
    have hx' : sqNorm x < 1 := by simpa using hx
    rw [controlFn_eq_zero_of_small hx', controlFn_eq_zero_of_small (hxy ▸ hx')]
  · rw [sqNorm_axisPoint, sqNorm_axisPoint]
  · have h3 : max (0 : ℝ) (2 ^ 2 - 1) = 3 := by
      rw [max_eq_right (by norm_num)]
      norm_num
    have h00 : axisPoint (0 : Fin 4) 2 0 = 2 := by simp [axisPoint]
    have h10 : axisPoint (1 : Fin 4) 2 0 = 0 := by simp [axisPoint]
    have h0 : controlFn (axisPoint (0 : Fin 4) 2) = 12 := by
      unfold controlFn
      rw [sqNorm_axisPoint, h3, h00]
      norm_num
    have h1 : controlFn (axisPoint (1 : Fin 4) 2) = 0 := by
      unfold controlFn
      rw [h10]
      simp
    rw [h0, h1]
    norm_num

end

end Aperanton.RotationInvarianceOfATwoPointFunctionAtEverySeparationFromShortSeparations4D
