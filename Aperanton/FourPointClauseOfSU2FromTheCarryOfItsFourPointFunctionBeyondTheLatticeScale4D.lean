/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D
import Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
import Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
import Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D

/-!
# The four-point clause of SU(2) from the carry of its four-point function beyond the scale of
# the lattice

Namespace
`Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's connected four-point function of the cube field, `connSiteCumulant4` of the plaquette
cube cell field, on the tori of the rungs of a two-loop schedule, with the scale
`canonicalCubeScale` of the rung to the fourth power: `torusQuad`.

## What it holds

1. THE KERNEL OF FOUR CUBES ON A LATTICE AXIS (`axis_kernel_floor`). There is `R` such that for
   every `t ≥ R` the kernel of four cubes of root 2291 at the four sites `0`, `t`, `2 t`, `3 t`
   of the lattice axis `0` is at least `axisFloor / t ^ 16`, with
   `axisFloor = 48⁻⁴ · 3 · 200000 / (81 (4 π²)⁴)`. No hypothesis.
   On the way: the value of the lattice projection between faces of two displaced cubes is an
   entry of root 1788 at the difference of the displacements (`proj_faces`), so the kernel is a
   sum over four faces of three cycles of four entries (`quadKernel_eq`); on the axis the limit
   numerators of root 2350 are exact, `pnum a b (n, 0, 0, 0) = n² pn0 a b` (`pnum_ax`), with
   `pn0 a b = 0` at two different planes and `pn0 a a = ± 4` (`pn0_off`, `pn0_diag`); each of
   the three sums of products of four numerators over the four faces is `393216`
   (`main_cycle1`, `main_cycle2`, `main_cycle3`).
2. FOUR CUBES ON AN AXIS UNDER WILSON'S WEIGHT, SU(2) (`su2_axis_fourPoint`). For `t ≥ 2`, an
   even side `M ≥ 16 (t³⁴)³⁶`, `β ≥ (t³⁴)³⁰⁰`, the kernel bound of 1 at `t`, and
   `4 quadPrice ≤ t axisFloor²`: `β⁴` times Wilson's connected four-point function of the cube
   field at the four cells `0`, `t`, `2 t`, `3 t` of the axis is at least
   `axisFloor / (2 t ^ 16)`. It is `all_quads` of root 2308 at the window `T = t³⁴`.
3. THE FLOOR OF EVERY GROUP FROM ONE LEVEL AND ITS CARRY (`fourPointFloor_of_level_and_carry`).
   For every compact group and every faithful carrier: if at one level `j₀` the four-point
   function `torusQuadAt` at four distinct cells `n` is positive, and at all but finitely many
   levels `m` every quadruple of points whose cells at the level `j₀` are `n` has
   `|torusQuad m x - torusQuad j₀ x| ≤ θ |torusQuad j₀ x|` with one `θ < 1`, then
   `CubeFieldFourPointFloorHyp` of root 1224 holds. The test functions are four bumps, each
   inside one of the four cells (`cellQuadruple`); the floor is `(1 - θ)` times the value at
   the level `j₀`.
4. THE FLOOR OF SU(2) FROM A CARRY (`su2_fourPointFloor_of_axisCarry`,
   `su2_fourPointFloor_of_carry`). For SU(2) with the fundamental plaquette function, along
   couplings with `log (1 / a m) / β m → 1 / c`, `c > 0`: `FourPointAxisCarry` (windows `t j`
   unbounded with `(t j)¹⁰²⁰⁰ ≤ β j` from a level on, one `θ < 1`, and at infinitely many
   levels `j` the carry of 3 from the cells `0`, `t j`, `2 t j`, `3 t j` of the axis) gives
   `CubeFieldFourPointFloorHyp`. `FourPointCarry`, in the words of `TwoPointCarry` of root 2391
   (errors `η j → 0`, all six pairs of cells between `t j` and `8 t j - 1` apart at the level
   `j`), gives `FourPointAxisCarry` (`fourPointAxisCarry_of_carry`).
5. THE CONJUNCT AND THE SECOND INPUT (`su2_hUrs_of_carry`,
   `su2_coverSpanningCutSetLayer2AHyp_of_two_carries`, and its form along the two-loop
   schedules). `FourPointCarry` gives the four-point conjunct of
   `CoverSpanningCutSetLayer2AHyp` (root 626) for SU(2); the bundle
   `CoverTwoAndFourPointCarryLayer2AHyp`, with `TwoPointCarry` and `FourPointCarry` in the
   places of the two-point clause and of the four-point conjunct, gives
   `CoverSpanningCutSetLayer2AHyp` for SU(2) in the fundamental representation.

## The constants at the values their hypotheses force

`axisFloor` is about `5.7 · 10⁻¹⁰`. The limit numerators are taken within `1 / 1000` of the
scaled entries; a product of four factors within `η ≤ 1` of four numbers of size at most `4`
is within `369 η` of their product (`prod_four_near`), and `24⁴ = 331776` quadruples of faces
give `393216 - 331776 · 369 / 1000 > 200000`. The window of 2 is `T = t³⁴`: the error of
`all_quads` is `(quadPrice / T)^(1/2)` and the kernel is at least `axisFloor / t ^ 16`, so the
error is at most half of the kernel once `4 quadPrice ≤ t² axisFloor²`. The floor of 3 is
`(1 - θ)` times a number that carries `β⁻⁴` and the sixteenth power of the reciprocal
distance of the cells at the level `j₀`; it is positive and it is not uniform in `j₀`.

## The controls

`pn0` is zero off the diagonal, so on the axis the three cycles are the sums of the fourth
powers of the diagonal; at four equal sites root 2308 holds the kernel from below by another
road (`quadKernel_same`). The statement 3 is empty of content if the carry fails at every
level: its hypothesis is then false. For SU(2) the positive level of 3 is a theorem (2), so
the statement 4 has no other hypothesis than the carry and the one-loop relation.

## The field it works towards

The four-point conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise h2A of the
end theorem of root 1594), for SU(2): it is here FROM the carry of the four-point function
from one level of a window to the later levels. The statement it takes: `FourPointCarry`.
-/

namespace Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D

set_option autoImplicit false
noncomputable section

/-! ## Section 1. Four factors near four numbers of size at most four -/

theorem abs_mul_sub_mul_le {a b c d η δ B D : ℝ} (h₁ : |a - b| ≤ η) (h₂ : |c - d| ≤ δ)
    (hb : |b| ≤ B) (hd : |d| ≤ D) : |a * c - b * d| ≤ η * (D + δ) + B * δ := by
  have e : a * c - b * d = (a - b) * c + b * (c - d) := by ring
  have hc : |c| ≤ D + δ := by
    have h := abs_sub_abs_le_abs_sub c d
    linarith
  have hη : 0 ≤ η := (abs_nonneg _).trans h₁
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  rw [e]
  calc |(a - b) * c + b * (c - d)| ≤ |(a - b) * c| + |b * (c - d)| := abs_add_le _ _
    _ = |a - b| * |c| + |b| * |c - d| := by rw [abs_mul, abs_mul]
    _ ≤ η * (D + δ) + B * δ :=
        add_le_add (mul_le_mul h₁ hc (abs_nonneg _) hη) (mul_le_mul hb h₂ (abs_nonneg _) hB)

/-- A product of four factors, each within `η ≤ 1` of a number of size at most `4`, is within
`369 η` of the product of the four numbers. -/
theorem prod_four_near {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (h₁ : |a₁ - b₁| ≤ η) (h₂ : |a₂ - b₂| ≤ η) (h₃ : |a₃ - b₃| ≤ η) (h₄ : |a₄ - b₄| ≤ η)
    (k₁ : |b₁| ≤ 4) (k₂ : |b₂| ≤ 4) (k₃ : |b₃| ≤ 4) (k₄ : |b₄| ≤ 4) :
    |a₁ * a₂ * a₃ * a₄ - b₁ * b₂ * b₃ * b₄| ≤ 369 * η := by
  have h12 := abs_mul_sub_mul_le h₁ h₂ k₁ k₂
  have h34 := abs_mul_sub_mul_le h₃ h₄ k₃ k₄
  have b12 : |b₁ * b₂| ≤ 16 := by
    rw [abs_mul]
    calc |b₁| * |b₂| ≤ 4 * 4 := mul_le_mul k₁ k₂ (abs_nonneg _) (by norm_num)
      _ = 16 := by norm_num
  have b34 : |b₃ * b₄| ≤ 16 := by
    rw [abs_mul]
    calc |b₃| * |b₄| ≤ 4 * 4 := mul_le_mul k₃ k₄ (abs_nonneg _) (by norm_num)
      _ = 16 := by norm_num
  have h := abs_mul_sub_mul_le h12 h34 b12 b34
  have e : a₁ * a₂ * a₃ * a₄ - b₁ * b₂ * b₃ * b₄ =
      a₁ * a₂ * (a₃ * a₄) - b₁ * b₂ * (b₃ * b₄) := by ring
  rw [e]
  refine h.trans ?_
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = η * (4 + η) + 4 * η := ⟨_, rfl⟩
  rw [← hs]
  have hs9 : s ≤ 9 * η := by
    rw [hs]
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have hs0 : 0 ≤ s := by
    rw [hs]
    nlinarith [mul_nonneg hη hη]
  have q1 : s * s ≤ s * (9 * η) := mul_le_mul_of_nonneg_left hs9 hs0
  have q2 : 9 * η * s ≤ 9 * η * (9 * η) :=
    mul_le_mul_of_nonneg_left hs9 (mul_nonneg (by norm_num) hη)
  have q3 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη
  nlinarith [q1, q2, q3, hs9]

section Kernel

open Filter
open Aperanton.ContinuumO4Restoration4D (CubeFace4D card_cubeFace4D)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (offset)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
open Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D (cubeFace)
open Aperanton.ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D (quad quadKernel)
open scoped Real Topology

/-! ## Section 2. The kernel of four cubes through the entries of the lattice projection -/

/-- The value of the lattice projection between a face of the cube displaced by `x` and a face
of the cube displaced by `y` is the entry at the difference `y - x`. -/
theorem proj_faces (x y : SiteZ4) (q p : CubeFace4D) :
    globalProj (basis (cubeFace x q)) (cubeFace y p) = entry (y - x) q p := by
  have e0 : globalProj (basis (cubeFace x q)) (cubeFace y p) =
      wcand (offset q + x) q.1.2 p.1.2.1.1 p.1.2.1.2 (offset p + y) :=
    globalProj_basis_apply (offset q + x) q.1.2 p.1.2 (offset p + y)
  have e1 : entry (y - x) q p =
      wcand (offset q) q.1.2 p.1.2.1.1 p.1.2.1.2 (offset p + (y - x)) :=
    globalProj_basis_apply (offset q) q.1.2 p.1.2 (offset p + (y - x))
  have e2 : offset p + y - (offset q + x) = offset p + (y - x) - offset q := by abel
  rw [e0, e1, wcand_plane, wcand_plane]
  simp only [dd_comp_sub, e2]

/-- The kernel of four cubes as a sum over four faces of three cycles of four entries. -/
theorem quadKernel_eq (x₀ x₁ x₂ x₃ : SiteZ4) :
    quadKernel x₀ x₁ x₂ x₃ = (48 ^ 4 : ℝ)⁻¹ *
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        3 * (entry (x₁ - x₀) q p * entry (x₂ - x₁) p u * entry (x₃ - x₂) u w *
              entry (x₃ - x₀) q w +
            entry (x₁ - x₀) q p * entry (x₃ - x₁) p w * entry (x₃ - x₂) u w *
              entry (x₂ - x₀) q u +
            entry (x₂ - x₀) q u * entry (x₂ - x₁) p u * entry (x₃ - x₁) p w *
              entry (x₃ - x₀) q w) := by
  unfold quadKernel
  simp only [quad, proj_faces]

/-! ## Section 3. The lattice axis -/

/-- The site of the lattice axis `0` at the position `n`. -/
def ax (n : ℤ) : SiteZ4 := fun μ => if μ = 0 then n else 0

theorem ax_zero (n : ℤ) : ax n 0 = n := ite_eq_left rfl

theorem ax_of_ne (n : ℤ) {μ : Fin 4} (h : μ ≠ 0) : ax n μ = 0 := ite_eq_right h

theorem ax_sub (m n : ℤ) : ax m - ax n = ax (m - n) := by
  funext μ
  by_cases h : μ = 0
  · subst h
    rw [Pi.sub_apply, ax_zero, ax_zero, ax_zero]
  · rw [Pi.sub_apply, ax_of_ne m h, ax_of_ne n h, ax_of_ne (m - n) h, sub_zero]

theorem ax_cast (n : ℤ) (μ : Fin 4) : ((ax n μ : ℤ) : ℝ) = (n : ℝ) * kr 0 μ := by
  by_cases h : μ = 0
  · subst h
    rw [ax_zero, kr_self, mul_one]
  · rw [ax_of_ne n h, kr_of_ne h, Int.cast_zero, mul_zero]

theorem normSq_ax (n : ℤ) : normSq (ax n) = (n : ℝ) ^ 2 := by
  unfold normSq
  rw [Fin.sum_univ_four, ax_zero, ax_of_ne n (by decide : (1 : Fin 4) ≠ 0),
    ax_of_ne n (by decide : (2 : Fin 4) ≠ 0), ax_of_ne n (by decide : (3 : Fin 4) ≠ 0)]
  norm_num

theorem infNorm_ax (n : ℤ) : infNormZ4 (ax n) = n.natAbs := by
  refine le_antisymm ?_ ?_
  · unfold infNormZ4
    refine Finset.sup_le fun μ _ => ?_
    by_cases h : μ = 0
    · subst h
      exact le_of_eq (congrArg Int.natAbs (ax_zero n))
    · rw [ax_of_ne n h]
      simp
  · have h := natAbs_le_infNorm (ax n) 0
    rwa [ax_zero] at h

/-- The numerator of the second derivative of the continuum kernel on the axis `0`. -/
def tt0 (i j : Fin 4) : ℝ := 8 * kr 0 i * kr 0 j - 2 * kr i j

theorem tt_ax (i j : Fin 4) (n : ℤ) : tt i j (ax n) = (n : ℝ) ^ 2 * tt0 i j := by
  unfold tt tt0
  rw [ax_cast, ax_cast, normSq_ax]
  ring

/-- The numerator of the limit of an entry between the planes `a` and `b` on the axis `0`. -/
def pn0 (a b : Plane) : ℝ :=
  kr a.1.2 b.1.1 * tt0 b.1.2 a.1.1 - kr a.1.1 b.1.1 * tt0 b.1.2 a.1.2 -
    kr a.1.2 b.1.2 * tt0 b.1.1 a.1.1 + kr a.1.1 b.1.2 * tt0 b.1.1 a.1.2

/-- On the axis the limit numerator is exact. -/
theorem pnum_ax (a b : Plane) (n : ℤ) : pnum a b (ax n) = (n : ℝ) ^ 2 * pn0 a b := by
  unfold pnum pn0
  simp only [tt_ax]
  ring

theorem pim_ax {n : ℤ} (hn : (n : ℝ) ≠ 0) (a b : Plane) :
    pim a b (ax n) = pn0 a b / (4 * π ^ 2) := by
  have h4pi : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  unfold pim
  rw [pnum_ax, normSq_ax, div_eq_div_iff (mul_ne_zero h4pi (pow_ne_zero 2 hn)) h4pi]
  ring

theorem plane_cases (a : Plane) :
    a = p01 ∨ a = p02 ∨ a = p03 ∨ a = p12 ∨ a = p13 ∨ a = p23 := by
  have h := Finset.mem_univ a
  rw [univ_plane] at h
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

set_option linter.unusedSimpArgs false in
/-- The limit numerator on the axis vanishes between two different planes. -/
theorem pn0_off {a b : Plane} (h : a ≠ b) : pn0 a b = 0 := by
  rcases plane_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases plane_cases b with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl h
      | (simp only [pn0, tt0, p01, p02, p03, p12, p13, p23, kr_self, kr_01, kr_02, kr_03,
          kr_10, kr_12, kr_13, kr_20, kr_21, kr_23, kr_30, kr_31, kr_32]
         norm_num)

set_option linter.unusedSimpArgs false in
/-- The limit numerator on the axis is `± 4` on the diagonal. -/
theorem pn0_diag (a : Plane) : pn0 a a ^ 2 = 16 := by
  rcases plane_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [pn0, tt0, p01, p02, p03, p12, p13, p23, kr_self, kr_01, kr_02, kr_03,
      kr_10, kr_12, kr_13, kr_20, kr_21, kr_23, kr_30, kr_31, kr_32]
     norm_num)

theorem abs_pn0_le (a b : Plane) : |pn0 a b| ≤ 4 := by
  by_cases h : a = b
  · rw [h]
    have h2 : pn0 b b ^ 2 ≤ 4 ^ 2 := by
      rw [pn0_diag]
      norm_num
    exact abs_le.mpr (abs_le_of_sq_le_sq' h2 (by norm_num))
  · rw [pn0_off h, abs_zero]
    norm_num

theorem pn0_diag_four (a : Plane) : pn0 a a ^ 4 = 256 := by
  have e : pn0 a a ^ 4 = (pn0 a a ^ 2) ^ 2 := by ring
  rw [e, pn0_diag]
  norm_num

theorem sum_pn0_four : ∑ a : Plane, pn0 a a ^ 4 = 1536 := by
  rw [Finset.sum_congr rfl fun a _ => pn0_diag_four a, sum_plane]
  norm_num

/-! ## Section 4. The entries on the axis against their limit numerators -/

/-- The entries of the lattice projection against their limits, uniformly in the two faces. -/
theorem entry_near_pim {ε₁ : ℝ} (hε : 0 < ε₁) :
    ∃ R : ℕ, ∀ x : SiteZ4, R ≤ infNormZ4 x → ∀ q p : CubeFace4D,
      |normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x| ≤ ε₁ := by
  have h1 : ∀ q p : CubeFace4D, ∀ᶠ x : SiteZ4 in cofinite,
      |normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x| ≤ ε₁ := fun q p => by
    have h := (Metric.tendsto_nhds.mp (tendsto_entry q p)) ε₁ hε
    filter_upwards [h] with x hx
    rw [Real.dist_eq, sub_zero] at hx
    exact hx.le
  have h2 : ∀ᶠ x : SiteZ4 in cofinite, ∀ q p : CubeFace4D,
      |normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x| ≤ ε₁ :=
    eventually_all.2 fun q => eventually_all.2 fun p => h1 q p
  have hfin : {x : SiteZ4 | ¬ ∀ q p : CubeFace4D,
      |normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x| ≤ ε₁}.Finite :=
    eventually_cofinite.1 h2
  obtain ⟨B, hB⟩ := (hfin.image infNormZ4).bddAbove
  refine ⟨B + 1, fun x hx => ?_⟩
  by_contra hcon
  have hmem : infNormZ4 x ∈ infNormZ4 '' {x : SiteZ4 | ¬ ∀ q p : CubeFace4D,
      |normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x| ≤ ε₁} := ⟨x, hcon, rfl⟩
  have hle := hB hmem
  omega

/-- The scaled entry of the lattice projection on the axis. -/
def fe (n : ℤ) (q p : CubeFace4D) : ℝ := 4 * π ^ 2 * (n : ℝ) ^ 4 * entry (ax n) q p

/-- THE ENTRIES ON THE AXIS. For every `η > 0` there is `R` such that at every position
`n ≥ R` of the axis every scaled entry is within `η` of its limit numerator. -/
theorem axis_entry {η : ℝ} (hη : 0 < η) :
    ∃ R : ℕ, ∀ n : ℤ, (R : ℤ) ≤ n → ∀ q p : CubeFace4D,
      |fe n q p - pn0 q.1.2 p.1.2| ≤ η := by
  have hpi : (0 : ℝ) < 4 * π ^ 2 := by positivity
  obtain ⟨R, hR⟩ := entry_near_pim (div_pos hη hpi)
  refine ⟨R + 1, fun n hn q p => ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by
    have h0 : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr (by omega)
    exact h0.ne'
  have hinf : R ≤ infNormZ4 (ax n) := by
    rw [infNorm_ax]
    omega
  have h := hR (ax n) hinf q p
  rw [normSq_ax, pim_ax hn0] at h
  have e : 4 * π ^ 2 * (n : ℝ) ^ 4 * entry (ax n) q p - pn0 q.1.2 p.1.2 =
      (((n : ℝ) ^ 2) ^ 2 * entry (ax n) q p - pn0 q.1.2 p.1.2 / (4 * π ^ 2)) *
        (4 * π ^ 2) := by
    rw [sub_mul, div_mul_cancel₀ _ hpi.ne']
    ring
  unfold fe
  rw [e, abs_mul, abs_of_pos hpi]
  calc |((n : ℝ) ^ 2) ^ 2 * entry (ax n) q p - pn0 q.1.2 p.1.2 / (4 * π ^ 2)| * (4 * π ^ 2)
      ≤ η / (4 * π ^ 2) * (4 * π ^ 2) := mul_le_mul_of_nonneg_right h hpi.le
    _ = η := div_mul_cancel₀ _ hpi.ne'

/-! ## Section 5. The three cycles of the limit numerators -/

/-- A sum over four faces of a function of their planes. -/
theorem sum_cubeFace4 (G : Plane → Plane → Plane → Plane → ℝ) :
    ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        G q.1.2 p.1.2 u.1.2 w.1.2 =
      256 * ∑ a : Plane, ∑ b : Plane, ∑ c : Plane, ∑ e : Plane, G a b c e := by
  have h1 : ∀ a b c : Plane, ∑ w : CubeFace4D, G a b c w.1.2 = 4 * ∑ e : Plane, G a b c e :=
    fun a b c => sum_cubeFace fun e => G a b c e
  have h2 : ∀ a b : Plane, ∑ u : CubeFace4D, 4 * ∑ e : Plane, G a b u.1.2 e =
      4 * ∑ c : Plane, 4 * ∑ e : Plane, G a b c e :=
    fun a b => sum_cubeFace fun c => 4 * ∑ e : Plane, G a b c e
  have h3 : ∀ a : Plane,
      ∑ p : CubeFace4D, 4 * ∑ c : Plane, 4 * ∑ e : Plane, G a p.1.2 c e =
        4 * ∑ b : Plane, 4 * ∑ c : Plane, 4 * ∑ e : Plane, G a b c e :=
    fun a => sum_cubeFace fun b => 4 * ∑ c : Plane, 4 * ∑ e : Plane, G a b c e
  have h4 : ∑ q : CubeFace4D, 4 * ∑ b : Plane, 4 * ∑ c : Plane, 4 * ∑ e : Plane,
        G q.1.2 b c e =
      4 * ∑ a : Plane, 4 * ∑ b : Plane, 4 * ∑ c : Plane, 4 * ∑ e : Plane, G a b c e :=
    sum_cubeFace fun a => 4 * ∑ b : Plane, 4 * ∑ c : Plane, 4 * ∑ e : Plane, G a b c e
  simp only [h1]
  simp only [h2]
  simp only [h3]
  rw [h4]
  simp only [← Finset.mul_sum]
  ring

theorem cycle_diag1 {n : Plane → Plane → ℝ} (hn : ∀ a b : Plane, a ≠ b → n a b = 0)
    (a : Plane) :
    ∑ b : Plane, ∑ c : Plane, ∑ e : Plane, n a b * n b c * n c e * n a e = n a a ^ 4 := by
  have h1 : ∀ b c : Plane, ∑ e : Plane, n a b * n b c * n c e * n a e =
      n a b * n b c * n c a * n a a := fun b c =>
    Finset.sum_eq_single a
      (fun e _ he => mul_eq_zero_of_right _ (hn a e (Ne.symm he)))
      (fun h => absurd (Finset.mem_univ a) h)
  have h2 : ∀ b : Plane, ∑ c : Plane, n a b * n b c * n c a * n a a =
      n a b * n b a * n a a * n a a := fun b =>
    Finset.sum_eq_single a
      (fun c _ hc => mul_eq_zero_of_left (mul_eq_zero_of_right _ (hn c a hc)) _)
      (fun h => absurd (Finset.mem_univ a) h)
  have h3 : ∑ b : Plane, n a b * n b a * n a a * n a a = n a a * n a a * n a a * n a a :=
    Finset.sum_eq_single a
      (fun b _ hb => mul_eq_zero_of_left (mul_eq_zero_of_left
        (mul_eq_zero_of_left (hn a b (Ne.symm hb)) _) _) _)
      (fun h => absurd (Finset.mem_univ a) h)
  simp only [h1, h2, h3]
  ring

theorem cycle_diag2 {n : Plane → Plane → ℝ} (hn : ∀ a b : Plane, a ≠ b → n a b = 0)
    (a : Plane) :
    ∑ b : Plane, ∑ c : Plane, ∑ e : Plane, n a b * n b e * n c e * n a c = n a a ^ 4 := by
  have h1 : ∀ b c : Plane, ∑ e : Plane, n a b * n b e * n c e * n a c =
      n a b * n b b * n c b * n a c := fun b c =>
    Finset.sum_eq_single b
      (fun e _ he => mul_eq_zero_of_left (mul_eq_zero_of_left
        (mul_eq_zero_of_right _ (hn b e (Ne.symm he))) _) _)
      (fun h => absurd (Finset.mem_univ b) h)
  have h2 : ∀ b : Plane, ∑ c : Plane, n a b * n b b * n c b * n a c =
      n a b * n b b * n a b * n a a := fun b =>
    Finset.sum_eq_single a
      (fun c _ hc => mul_eq_zero_of_right _ (hn a c (Ne.symm hc)))
      (fun h => absurd (Finset.mem_univ a) h)
  have h3 : ∑ b : Plane, n a b * n b b * n a b * n a a = n a a * n a a * n a a * n a a :=
    Finset.sum_eq_single a
      (fun b _ hb => mul_eq_zero_of_left (mul_eq_zero_of_left
        (mul_eq_zero_of_left (hn a b (Ne.symm hb)) _) _) _)
      (fun h => absurd (Finset.mem_univ a) h)
  simp only [h1, h2, h3]
  ring

theorem cycle_diag3 {n : Plane → Plane → ℝ} (hn : ∀ a b : Plane, a ≠ b → n a b = 0)
    (a : Plane) :
    ∑ b : Plane, ∑ c : Plane, ∑ e : Plane, n a c * n b c * n b e * n a e = n a a ^ 4 := by
  have h1 : ∀ b c : Plane, ∑ e : Plane, n a c * n b c * n b e * n a e =
      n a c * n b c * n b a * n a a := fun b c =>
    Finset.sum_eq_single a
      (fun e _ he => mul_eq_zero_of_right _ (hn a e (Ne.symm he)))
      (fun h => absurd (Finset.mem_univ a) h)
  have h2 : ∀ b : Plane, ∑ c : Plane, n a c * n b c * n b a * n a a =
      n a a * n b a * n b a * n a a := fun b =>
    Finset.sum_eq_single a
      (fun c _ hc => mul_eq_zero_of_left (mul_eq_zero_of_left
        (mul_eq_zero_of_left (hn a c (Ne.symm hc)) _) _) _)
      (fun h => absurd (Finset.mem_univ a) h)
  have h3 : ∑ b : Plane, n a a * n b a * n b a * n a a = n a a * n a a * n a a * n a a :=
    Finset.sum_eq_single a
      (fun b _ hb => mul_eq_zero_of_left (mul_eq_zero_of_left
        (mul_eq_zero_of_right _ (hn b a hb)) _) _)
      (fun h => absurd (Finset.mem_univ a) h)
  simp only [h1, h2, h3]
  ring

/-- The first cycle of the limit numerators over four faces. -/
theorem main_cycle1 :
    ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
      pn0 q.1.2 p.1.2 * pn0 p.1.2 u.1.2 * pn0 u.1.2 w.1.2 * pn0 q.1.2 w.1.2 = 393216 := by
  have h0 := sum_cubeFace4 (fun a b c e : Plane => pn0 a b * pn0 b c * pn0 c e * pn0 a e)
  have h1 : ∑ a : Plane, ∑ b : Plane, ∑ c : Plane, ∑ e : Plane,
      pn0 a b * pn0 b c * pn0 c e * pn0 a e = 1536 := by
    rw [Finset.sum_congr rfl fun a _ => cycle_diag1 (n := pn0) (fun a b h => pn0_off h) a]
    exact sum_pn0_four
  rw [h1] at h0
  exact h0.trans (by norm_num)

/-- The second cycle of the limit numerators over four faces. -/
theorem main_cycle2 :
    ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
      pn0 q.1.2 p.1.2 * pn0 p.1.2 w.1.2 * pn0 u.1.2 w.1.2 * pn0 q.1.2 u.1.2 = 393216 := by
  have h0 := sum_cubeFace4 (fun a b c e : Plane => pn0 a b * pn0 b e * pn0 c e * pn0 a c)
  have h1 : ∑ a : Plane, ∑ b : Plane, ∑ c : Plane, ∑ e : Plane,
      pn0 a b * pn0 b e * pn0 c e * pn0 a c = 1536 := by
    rw [Finset.sum_congr rfl fun a _ => cycle_diag2 (n := pn0) (fun a b h => pn0_off h) a]
    exact sum_pn0_four
  rw [h1] at h0
  exact h0.trans (by norm_num)

/-- The third cycle of the limit numerators over four faces. -/
theorem main_cycle3 :
    ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
      pn0 q.1.2 u.1.2 * pn0 p.1.2 u.1.2 * pn0 p.1.2 w.1.2 * pn0 q.1.2 w.1.2 = 393216 := by
  have h0 := sum_cubeFace4 (fun a b c e : Plane => pn0 a c * pn0 b c * pn0 b e * pn0 a e)
  have h1 : ∑ a : Plane, ∑ b : Plane, ∑ c : Plane, ∑ e : Plane,
      pn0 a c * pn0 b c * pn0 b e * pn0 a e = 1536 := by
    rw [Finset.sum_congr rfl fun a _ => cycle_diag3 (n := pn0) (fun a b h => pn0_off h) a]
    exact sum_pn0_four
  rw [h1] at h0
  exact h0.trans (by norm_num)

theorem sum_sub_const4 (G : CubeFace4D → CubeFace4D → CubeFace4D → CubeFace4D → ℝ) (c : ℝ) :
    ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D, (G q p u w - c) =
      (∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D, G q p u w) -
        331776 * c := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
    nsmul_eq_mul]
  push_cast
  ring

/-- A sum over four faces from below: each term within `369 η` of a term of a sum equal to
`393216`. -/
theorem sum4_lower {A N : CubeFace4D → CubeFace4D → CubeFace4D → CubeFace4D → ℝ} {η : ℝ}
    (hmain : ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
      N q p u w = 393216)
    (hterm : ∀ q p u w : CubeFace4D, |A q p u w - N q p u w| ≤ 369 * η) :
    393216 - 331776 * (369 * η) ≤
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D, A q p u w := by
  have e := sum_sub_const4 N (369 * η)
  rw [hmain] at e
  rw [← e]
  exact Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ =>
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => by
      linarith [(abs_le.mp (hterm q p u w)).1]

theorem cycle1_lower {F₁ F₂ F₃ F₄ : CubeFace4D → CubeFace4D → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1)
    (h₁ : ∀ q p : CubeFace4D, |F₁ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₂ : ∀ q p : CubeFace4D, |F₂ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₃ : ∀ q p : CubeFace4D, |F₃ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₄ : ∀ q p : CubeFace4D, |F₄ q p - pn0 q.1.2 p.1.2| ≤ η) :
    393216 - 331776 * (369 * η) ≤
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        F₁ q p * F₂ p u * F₃ u w * F₄ q w :=
  sum4_lower (A := fun q p u w => F₁ q p * F₂ p u * F₃ u w * F₄ q w)
    (N := fun q p u w =>
      pn0 q.1.2 p.1.2 * pn0 p.1.2 u.1.2 * pn0 u.1.2 w.1.2 * pn0 q.1.2 w.1.2)
    main_cycle1
    (fun q p u w => prod_four_near hη hη1 (h₁ q p) (h₂ p u) (h₃ u w) (h₄ q w)
      (abs_pn0_le _ _) (abs_pn0_le _ _) (abs_pn0_le _ _) (abs_pn0_le _ _))

theorem cycle2_lower {F₁ F₂ F₃ F₄ : CubeFace4D → CubeFace4D → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1)
    (h₁ : ∀ q p : CubeFace4D, |F₁ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₂ : ∀ q p : CubeFace4D, |F₂ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₃ : ∀ q p : CubeFace4D, |F₃ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₄ : ∀ q p : CubeFace4D, |F₄ q p - pn0 q.1.2 p.1.2| ≤ η) :
    393216 - 331776 * (369 * η) ≤
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        F₁ q p * F₂ p w * F₃ u w * F₄ q u :=
  sum4_lower (A := fun q p u w => F₁ q p * F₂ p w * F₃ u w * F₄ q u)
    (N := fun q p u w =>
      pn0 q.1.2 p.1.2 * pn0 p.1.2 w.1.2 * pn0 u.1.2 w.1.2 * pn0 q.1.2 u.1.2)
    main_cycle2
    (fun q p u w => prod_four_near hη hη1 (h₁ q p) (h₂ p w) (h₃ u w) (h₄ q u)
      (abs_pn0_le _ _) (abs_pn0_le _ _) (abs_pn0_le _ _) (abs_pn0_le _ _))

theorem cycle3_lower {F₁ F₂ F₃ F₄ : CubeFace4D → CubeFace4D → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1)
    (h₁ : ∀ q p : CubeFace4D, |F₁ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₂ : ∀ q p : CubeFace4D, |F₂ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₃ : ∀ q p : CubeFace4D, |F₃ q p - pn0 q.1.2 p.1.2| ≤ η)
    (h₄ : ∀ q p : CubeFace4D, |F₄ q p - pn0 q.1.2 p.1.2| ≤ η) :
    393216 - 331776 * (369 * η) ≤
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        F₁ q u * F₂ p u * F₃ p w * F₄ q w :=
  sum4_lower (A := fun q p u w => F₁ q u * F₂ p u * F₃ p w * F₄ q w)
    (N := fun q p u w =>
      pn0 q.1.2 u.1.2 * pn0 p.1.2 u.1.2 * pn0 p.1.2 w.1.2 * pn0 q.1.2 w.1.2)
    main_cycle3
    (fun q p u w => prod_four_near hη hη1 (h₁ q u) (h₂ p u) (h₃ p w) (h₄ q w)
      (abs_pn0_le _ _) (abs_pn0_le _ _) (abs_pn0_le _ _) (abs_pn0_le _ _))

/-! ## Section 6. The kernel of four cubes on the axis -/

/-- The first cycle sum of the entries of the lattice projection on the axis. -/
def cyc1 (a b c e : ℤ) : ℝ :=
  ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
    entry (ax a) q p * entry (ax b) p u * entry (ax c) u w * entry (ax e) q w

/-- The second cycle sum of the entries of the lattice projection on the axis. -/
def cyc2 (a b c e : ℤ) : ℝ :=
  ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
    entry (ax a) q p * entry (ax b) p w * entry (ax c) u w * entry (ax e) q u

/-- The third cycle sum of the entries of the lattice projection on the axis. -/
def cyc3 (a b c e : ℤ) : ℝ :=
  ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
    entry (ax a) q u * entry (ax b) p u * entry (ax c) p w * entry (ax e) q w

theorem sum_fe1 (a b c e : ℤ) :
    ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        fe a q p * fe b p u * fe c u w * fe e q w =
      (4 * π ^ 2) ^ 4 * ((a : ℝ) * b * c * e) ^ 4 * cyc1 a b c e := by
  unfold cyc1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  unfold fe
  ring

theorem sum_fe2 (a b c e : ℤ) :
    ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        fe a q p * fe b p w * fe c u w * fe e q u =
      (4 * π ^ 2) ^ 4 * ((a : ℝ) * b * c * e) ^ 4 * cyc2 a b c e := by
  unfold cyc2
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  unfold fe
  ring

theorem sum_fe3 (a b c e : ℤ) :
    ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        fe a q u * fe b p u * fe c p w * fe e q w =
      (4 * π ^ 2) ^ 4 * ((a : ℝ) * b * c * e) ^ 4 * cyc3 a b c e := by
  unfold cyc3
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  unfold fe
  ring

/-- The kernel of four cubes at the sites `0`, `t`, `2 t`, `3 t` of the axis. -/
theorem quadKernel_axis (t : ℤ) :
    quadKernel (ax 0) (ax t) (ax (2 * t)) (ax (3 * t)) =
      (48 ^ 4 : ℝ)⁻¹ * (3 * (cyc1 t t t (3 * t) + cyc2 t (2 * t) t (2 * t) +
        cyc3 (2 * t) t (2 * t) (3 * t))) := by
  have g01 : ax t - ax 0 = ax t := by rw [ax_sub, sub_zero]
  have g12 : ax (2 * t) - ax t = ax t := by
    rw [ax_sub]
    congr 1
    ring
  have g23 : ax (3 * t) - ax (2 * t) = ax t := by
    rw [ax_sub]
    congr 1
    ring
  have g03 : ax (3 * t) - ax 0 = ax (3 * t) := by rw [ax_sub, sub_zero]
  have g13 : ax (3 * t) - ax t = ax (2 * t) := by
    rw [ax_sub]
    congr 1
    ring
  have g02 : ax (2 * t) - ax 0 = ax (2 * t) := by rw [ax_sub, sub_zero]
  rw [quadKernel_eq, g01, g12, g23, g03, g13, g02]
  congr 1
  unfold cyc1 cyc2 cyc3
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]

/-- The floor of the kernel of four cubes on the axis, in units of the sixteenth power of the
reciprocal spacing. -/
def axisFloor : ℝ := (48 ^ 4 : ℝ)⁻¹ * (3 * (200000 / (81 * (4 * π ^ 2) ^ 4)))

theorem axisFloor_pos : 0 < axisFloor := by
  unfold axisFloor
  positivity

/-- THE KERNEL OF FOUR CUBES ON A LATTICE AXIS. There is `R` such that for every `t ≥ R` the
kernel of four cubes at the sites `0`, `t`, `2 t`, `3 t` of the lattice axis `0` is at least
`axisFloor / t ^ 16`. -/
theorem axis_kernel_floor : ∃ R : ℕ, ∀ t : ℕ, R ≤ t →
    axisFloor / (t : ℝ) ^ 16 ≤
      quadKernel (ax 0) (ax (t : ℤ)) (ax (2 * (t : ℤ))) (ax (3 * (t : ℤ))) := by
  obtain ⟨R, hR⟩ := axis_entry (by norm_num : (0 : ℝ) < 1 / 1000)
  refine ⟨R + 1, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := hR (t : ℤ) (by omega)
  have h2 := hR (2 * (t : ℤ)) (by omega)
  have h3 := hR (3 * (t : ℤ)) (by omega)
  have hη0 : (0 : ℝ) ≤ 1 / 1000 := by norm_num
  have hη1 : (1 / 1000 : ℝ) ≤ 1 := by norm_num
  have c1 := cycle1_lower hη0 hη1 h1 h1 h1 h3
  have c2 := cycle2_lower hη0 hη1 h1 h2 h1 h2
  have c3 := cycle3_lower hη0 hη1 h2 h1 h2 h3
  rw [sum_fe1] at c1
  rw [sum_fe2] at c2
  rw [sum_fe3] at c3
  rw [quadKernel_axis]
  obtain ⟨x1, hx1⟩ : ∃ x : ℝ, x = cyc1 (t : ℤ) (t : ℤ) (t : ℤ) (3 * (t : ℤ)) := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x : ℝ, x = cyc2 (t : ℤ) (2 * (t : ℤ)) (t : ℤ) (2 * (t : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x : ℝ, x = cyc3 (2 * (t : ℤ)) (t : ℤ) (2 * (t : ℤ)) (3 * (t : ℤ)) :=
    ⟨_, rfl⟩
  rw [← hx1, ← hx2, ← hx3]
  rw [← hx1] at c1
  rw [← hx2] at c2
  rw [← hx3] at c3
  push_cast at c1 c2 c3
  have c1' : (200000 : ℝ) ≤ 81 * ((4 * π ^ 2) ^ 4 * (t : ℝ) ^ 16) * x1 := by linarith
  have c2' : (0 : ℝ) ≤ 256 * ((4 * π ^ 2) ^ 4 * (t : ℝ) ^ 16) * x2 := by linarith
  have c3' : (0 : ℝ) ≤ 20736 * ((4 * π ^ 2) ^ 4 * (t : ℝ) ^ 16) * x3 := by linarith
  have hD : (0 : ℝ) < (4 * π ^ 2) ^ 4 * (t : ℝ) ^ 16 :=
    mul_pos (by positivity) (pow_pos ht0 16)
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (4 * π ^ 2) ^ 4 * (t : ℝ) ^ 16 := ⟨_, rfl⟩
  rw [← hDdef] at hD c1' c2' c3'
  have hx2n : 0 ≤ x2 := by
    by_contra hneg
    have hp := mul_pos hD (neg_pos.mpr (not_le.mp hneg))
    linarith
  have hx3n : 0 ≤ x3 := by
    by_contra hneg
    have hp := mul_pos hD (neg_pos.mpr (not_le.mp hneg))
    linarith
  have hx1l : 200000 / (81 * D) ≤ x1 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hD)]
    linarith
  have e : axisFloor / (t : ℝ) ^ 16 = (48 ^ 4 : ℝ)⁻¹ * (3 * (200000 / (81 * D))) := by
    rw [hDdef]
    unfold axisFloor
    rw [mul_div_assoc, mul_div_assoc, div_div, mul_assoc]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

end Kernel

section Clause

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open scoped Real

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "kap4" => Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4
local notation "kernel4" =>
  Aperanton.ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D.quadKernel
local notation "price4" =>
  Aperanton.FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D.quadPrice

/-! ## Section 7. The four-point function on the tori of the rungs -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The four-point function of the rescaled cube field on the torus of the level `m`, at the
spacing and the scale of the level: the fourth power of the scale times Wilson's connected
four-point function of the cube field at the cells of the four points. -/
def torusQuad {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ) (x : SpacetimeN 4) : ℝ :=
  canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
    kap4 G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (plaqCubeCellField F.wilsonPlaq)
      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i))

/-- The four-point function of the rescaled cube field on the torus of the level `m` at four
cells. -/
def torusQuadAt {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ) (n : Fin 4 → SiteZ4) : ℝ :=
  canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
    kap4 G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (plaqCubeCellField F.wilsonPlaq)
      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i))

theorem torusQuad_of_cells {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} {M₁ : ℕ}
    [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ} {j : ℕ} {n : Fin 4 → SiteZ4} {x : SpacetimeN 4}
    (h : ∀ i : Fin 4, cellIdx (twoLoopSpacing ℓ_conf M₁ j) 4 x i = n i) :
    torusQuad F ℓ_conf M₁ K β_sc j x = torusQuadAt F ℓ_conf M₁ K β_sc j n := by
  unfold torusQuad torusQuadAt
  simp only [h]

/-! ## Section 8. Four bumps inside four cells -/

/-- The centre of the cell `k` at the spacing `a`. -/
def cellCentre (a : ℝ) (k : SiteZ4) (μ : Fin 4) : ℝ := ((k μ : ℝ) + 1 / 2) * a

/-- A bound of the coordinates of four cells. -/
def cellBound (n : Fin 4 → SiteZ4) : ℝ := ∑ i : Fin 4, ∑ μ : Fin 4, |(n i μ : ℝ)|

theorem cellBound_nonneg (n : Fin 4 → SiteZ4) : 0 ≤ cellBound n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_cellBound (n : Fin 4 → SiteZ4) (i μ : Fin 4) : |(n i μ : ℝ)| ≤ cellBound n := by
  unfold cellBound
  have h1 : |(n i μ : ℝ)| ≤ ∑ ν : Fin 4, |(n i ν : ℝ)| :=
    Finset.single_le_sum (f := fun ν : Fin 4 => |(n i ν : ℝ)|) (fun ν _ => abs_nonneg _)
      (Finset.mem_univ μ)
  have h2 : ∑ ν : Fin 4, |(n i ν : ℝ)| ≤ ∑ k : Fin 4, ∑ ν : Fin 4, |(n k ν : ℝ)| :=
    Finset.single_le_sum (f := fun k : Fin 4 => ∑ ν : Fin 4, |(n k ν : ℝ)|)
      (fun k _ => Finset.sum_nonneg fun ν _ => abs_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

/-- Four bumps, the `i`-th inside the cell `n i` at the spacing `a`: a separated test
quadruple for four distinct cells. -/
def cellQuadruple (a : ℝ) (ha : 0 < a) (n : Fin 4 → SiteZ4)
    (hn : ∀ i k : Fin 4, i ≠ k → n i ≠ n k) : SeparatedTestQuadruple4D where
  δ := a / 2
  R := 2 * (cellBound n + 1) * a
  hδ := half_pos ha
  hR := mul_pos (mul_pos two_pos (by linarith [cellBound_nonneg n])) ha
  f := fun i ↦ cubeBump4D (a / 4) (div_pos ha (by norm_num)) (cellCentre a (n i))
  hf_bdd := by
    intro k v hv
    have hc : ∀ μ : Fin 4, |v μ - cellCentre a (n k) μ| < a / 4 :=
      cubeBump4DRaw_coord_lt_of_ne_zero (div_pos ha (by norm_num)) hv
    have hB := cellBound_nonneg n
    have hv_coord : ∀ μ : Fin 4, (v μ) ^ 2 ≤ ((cellBound n + 1) * a) ^ 2 := fun μ ↦ by
      have h1 := (hc μ).le
      have h2 : |cellCentre a (n k) μ| ≤ (cellBound n + 1 / 2) * a := by
        unfold cellCentre
        rw [abs_mul, abs_of_pos ha]
        refine mul_le_mul_of_nonneg_right ?_ ha.le
        have h3 := abs_le_cellBound n k μ
        have h4 := abs_add_le ((n k μ : ℝ)) (1 / 2)
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h4
        linarith
      have h5 : |v μ| ≤ |v μ - cellCentre a (n k) μ| + |cellCentre a (n k) μ| := by
        have h6 := abs_add_le (v μ - cellCentre a (n k) μ) (cellCentre a (n k) μ)
        rwa [sub_add_cancel] at h6
      have habs : |v μ| ≤ (cellBound n + 1) * a := by linarith
      exact sq_le_sq.mpr (by rwa [abs_of_pos (mul_pos (by linarith) ha)])
    rw [euclidNormSq4_eq]
    have s0 := hv_coord 0
    have s1 := hv_coord 1
    have s2 := hv_coord 2
    have s3 := hv_coord 3
    nlinarith
  hf_sep := by
    intro i k hik u v hu hv
    have hr : 0 < a / 4 := div_pos ha (by norm_num)
    obtain ⟨μ, hμ⟩ := Function.ne_iff.mp (hn i k hik)
    have hu_μ : |u μ - cellCentre a (n i) μ| < a / 4 :=
      cubeBump4DRaw_coord_lt_of_ne_zero hr hu μ
    have hv_μ : |v μ - cellCentre a (n k) μ| < a / 4 :=
      cubeBump4DRaw_coord_lt_of_ne_zero hr hv μ
    have hint : (1 : ℝ) ≤ |(n i μ : ℝ) - (n k μ : ℝ)| := by
      have h1 : n i μ - n k μ ≠ 0 := sub_ne_zero.mpr hμ
      have h2 : (1 : ℤ) ≤ |n i μ - n k μ| := Int.one_le_abs h1
      exact_mod_cast h2
    have hctr : a ≤ |cellCentre a (n i) μ - cellCentre a (n k) μ| := by
      have e : cellCentre a (n i) μ - cellCentre a (n k) μ =
          ((n i μ : ℝ) - (n k μ : ℝ)) * a := by
        unfold cellCentre
        ring
      rw [e, abs_mul, abs_of_pos ha]
      calc a = 1 * a := (one_mul a).symm
        _ ≤ |(n i μ : ℝ) - (n k μ : ℝ)| * a := mul_le_mul_of_nonneg_right hint ha.le
    have hgap : a / 2 ≤ |u μ - v μ| := by
      have htri : |cellCentre a (n i) μ - cellCentre a (n k) μ| ≤
          |u μ - v μ| + |u μ - cellCentre a (n i) μ| + |v μ - cellCentre a (n k) μ| := by
        have e : cellCentre a (n i) μ - cellCentre a (n k) μ =
            (u μ - v μ) - (u μ - cellCentre a (n i) μ) + (v μ - cellCentre a (n k) μ) := by
          ring
        rw [e]
        calc |(u μ - v μ) - (u μ - cellCentre a (n i) μ) + (v μ - cellCentre a (n k) μ)|
            ≤ |(u μ - v μ) - (u μ - cellCentre a (n i) μ)| +
                |v μ - cellCentre a (n k) μ| := abs_add_le _ _
          _ ≤ |u μ - v μ| + |u μ - cellCentre a (n i) μ| + |v μ - cellCentre a (n k) μ| :=
              add_le_add (abs_sub _ _) le_rfl
      linarith
    have hsq_μ : (a / 2) ^ 2 ≤ (u μ - v μ) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos (half_pos ha)])
    have hle_sum : (u μ - v μ) ^ 2 ≤ euclidNormSq4 (u - v) :=
      Finset.single_le_sum (fun ν _ ↦ sq_nonneg (u ν - v ν)) (Finset.mem_univ μ)
    exact hsq_μ.trans hle_sum

/-- The four bumps: every point of the support of the `i`-th lies in the cell `n i`; they are
real and nonnegative; the product of their integrals is positive. -/
theorem cellQuadruple_props {a : ℝ} (ha : 0 < a) (n : Fin 4 → SiteZ4)
    (hn : ∀ i k : Fin 4, i ≠ k → n i ≠ n k) :
    (∀ (i : Fin 4) (v : Spacetime4), (cellQuadruple a ha n hn).f i v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / a⌋ = n i μ) ∧
    (∀ (i : Fin 4) (v : Spacetime4), ((cellQuadruple a ha n hn).f i v).im = 0) ∧
    (∀ (i : Fin 4) (v : Spacetime4), 0 ≤ ((cellQuadruple a ha n hn).f i v).re) ∧
    0 < Aperanton.LatticePlanarSquareCumulant4D.quadIntegralProd
      (cellQuadruple a ha n hn) := by
  have hr : 0 < a / 4 := div_pos ha (by norm_num)
  have him : ∀ (i : Fin 4) (v : Spacetime4), ((cellQuadruple a ha n hn).f i v).im = 0 :=
    fun i v ↦ cubeBump4D_im_eq_zero (a / 4) hr (cellCentre a (n i)) v
  have hnn : ∀ (i : Fin 4) (v : Spacetime4), 0 ≤ ((cellQuadruple a ha n hn).f i v).re :=
    fun i v ↦ cubeBump4D_re_nonneg (a / 4) hr (cellCentre a (n i)) v
  have hloc : ∀ (i : Fin 4) (v : Spacetime4), (cellQuadruple a ha n hn).f i v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / a⌋ = n i μ := by
    intro i v hv μ
    have hc : |v μ - cellCentre a (n i) μ| < a / 4 :=
      cubeBump4DRaw_coord_lt_of_ne_zero hr hv μ
    unfold cellCentre at hc
    rw [abs_lt] at hc
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ ha]
      linarith [hc.1]
    · rw [div_lt_iff₀ ha]
      linarith [hc.2]
  have hint_pos : ∀ i : Fin 4,
      0 < (∫ v : Spacetime4, (cellQuadruple a ha n hn).f i v).re := by
    intro i
    have hre_comm := (Complex.reCLM.integral_comp_comm
      (((cellQuadruple a ha n hn).f i).integrable (μ := volume))).symm
    dsimp only [Complex.reCLM_apply] at hre_comm
    rw [hre_comm]
    refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero
      (x := cellCentre a (n i))
      (Complex.continuous_re.comp ((cellQuadruple a ha n hn).f i).continuous)
      (Complex.reCLM.integrable_comp
        (((cellQuadruple a ha n hn).f i).integrable (μ := volume)))
      (fun v ↦ hnn i v)
      (cubeBump4D_re_center_pos (a / 4) hr (cellCentre a (n i))).ne'
  refine ⟨hloc, him, hnn, ?_⟩
  unfold Aperanton.LatticePlanarSquareCumulant4D.quadIntegralProd
  exact Finset.prod_pos fun i _ ↦ hint_pos i

/-! ## Section 9. The floor of every group from one level and its carry -/

/-- THE FLOOR FROM ONE LEVEL AND ITS CARRY. For every compact group and every faithful
carrier: if at one level `j₀` the four-point function at four distinct cells `n` is positive,
and at all but finitely many levels `m` every quadruple of points whose cells at the level `j₀`
are `n` has its four-point function within `θ` times its value at the level `j₀` of that value,
with `θ < 1`, then the floor `CubeFieldFourPointFloorHyp` holds. -/
theorem fourPointFloor_of_level_and_carry {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (j₀ : ℕ) (n : Fin 4 → SiteZ4) (hn : ∀ i k : Fin 4, i ≠ k → n i ≠ n k)
    {θ : ℝ} (hθ : θ < 1) (hval : 0 < torusQuadAt F ℓ_conf M₁ K β_sc j₀ n)
    (hcarry : ∀ᶠ m in atTop, ∀ x : SpacetimeN 4,
      (∀ i : Fin 4, cellIdx (twoLoopSpacing ℓ_conf M₁ j₀) 4 x i = n i) →
      |torusQuad F ℓ_conf M₁ K β_sc m x - torusQuad F ℓ_conf M₁ K β_sc j₀ x| ≤
        θ * |torusQuad F ℓ_conf M₁ K β_sc j₀ x|) :
    CubeFieldFourPointFloorHyp F ℓ_conf M₁ K β_sc := by
  obtain ⟨hapos, _, _, _⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  obtain ⟨hloc, him, hnn, hint⟩ := cellQuadruple_props (hapos j₀) n hn
  refine ⟨cellQuadruple (twoLoopSpacing ℓ_conf M₁ j₀) (hapos j₀) n hn,
    (1 - θ) * torusQuadAt F ℓ_conf M₁ K β_sc j₀ n, him, hnn, hint,
    mul_pos (by linarith) hval, ?_⟩
  filter_upwards [hcarry] with m hm x hx
  have hcells : ∀ i : Fin 4, cellIdx (twoLoopSpacing ℓ_conf M₁ j₀) 4 x i = n i := fun i =>
    funext fun μ => hloc i (x i) (hx i) μ
  have h := hm x hcells
  rw [torusQuad_of_cells F hcells, abs_of_pos hval] at h
  have h2 := (abs_le.mp h).1
  change (1 - θ) * torusQuadAt F ℓ_conf M₁ K β_sc j₀ n ≤ torusQuad F ℓ_conf M₁ K β_sc m x
  linarith

/-! ## Section 10. Four cubes on an axis under Wilson's weight, SU(2) -/

/-- Four cells on the lattice axis `0` at the spacing `t`. -/
def axisCells (t : ℕ) (i : Fin 4) : SiteZ4 := ax ((i.val : ℤ) * (t : ℤ))

theorem axisCells_zero (t : ℕ) : axisCells t 0 = ax 0 := by
  have e : ((0 : Fin 4).val) = 0 := by decide
  unfold axisCells
  rw [e, Nat.cast_zero, zero_mul]

theorem axisCells_one (t : ℕ) : axisCells t 1 = ax (t : ℤ) := by
  have e : ((1 : Fin 4).val) = 1 := by decide
  unfold axisCells
  rw [e, Nat.cast_one, one_mul]

theorem axisCells_two (t : ℕ) : axisCells t 2 = ax (2 * (t : ℤ)) := by
  have e : ((2 : Fin 4).val) = 2 := by decide
  unfold axisCells
  rw [e, Nat.cast_ofNat]

theorem axisCells_three (t : ℕ) : axisCells t 3 = ax (3 * (t : ℤ)) := by
  have e : ((3 : Fin 4).val) = 3 := by decide
  unfold axisCells
  rw [e, Nat.cast_ofNat]

theorem axisCells_ne {t : ℕ} (ht : 1 ≤ t) :
    ∀ i k : Fin 4, i ≠ k → axisCells t i ≠ axisCells t k := by
  intro i k hik h
  have h0 := congrFun h 0
  unfold axisCells at h0
  rw [ax_zero, ax_zero] at h0
  have ht' : (t : ℤ) ≠ 0 := by
    have h1 : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht
    exact h1.ne'
  have h1 := mul_right_cancel₀ ht' h0
  exact hik (Fin.ext (by exact_mod_cast h1))

theorem axisCells_infNorm_le (t : ℕ) (i : Fin 4) : infNormZ4 (axisCells t i) ≤ 3 * t := by
  unfold axisCells
  rw [infNorm_ax, Int.natAbs_mul]
  have hi := i.isLt
  have e1 : ((i.val : ℤ)).natAbs = i.val := by omega
  have e2 : ((t : ℤ)).natAbs = t := by omega
  rw [e1, e2]
  exact Nat.mul_le_mul_right t (by omega)

/-- The four cells of the axis are pairwise between `t` and `8 t - 1` apart. -/
theorem axis_window {t : ℕ} (ht : 1 ≤ t) {i k : Fin 4} (hik : i ≠ k) :
    t ≤ infNormZ4 (axisCells t k - axisCells t i) ∧
      infNormZ4 (axisCells t k - axisCells t i) + 1 ≤ 8 * t := by
  have e : axisCells t k - axisCells t i = ax (((k.val : ℤ) - (i.val : ℤ)) * (t : ℤ)) := by
    unfold axisCells
    rw [ax_sub, sub_mul]
  rw [e, infNorm_ax, Int.natAbs_mul]
  have hk := k.isLt
  have hi := i.isLt
  have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have hD : 1 ≤ ((k.val : ℤ) - (i.val : ℤ)).natAbs ∧
      ((k.val : ℤ) - (i.val : ℤ)).natAbs ≤ 3 := by omega
  have e2 : ((t : ℤ)).natAbs = t := by omega
  rw [e2]
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = ((k.val : ℤ) - (i.val : ℤ)).natAbs := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have h1 : t ≤ D * t := Nat.le_mul_of_pos_left t hD.1
  have h2 : D * t ≤ 3 * t := Nat.mul_le_mul_right t hD.2
  omega

theorem idxSite_eq_atSite {M : ℕ} [NeZero M] (k : SiteZ4) :
    idxSite (cube4 M) k = atSite (idxSite (cube4 M) (0 : SiteZ4)) k := by
  funext μ
  change ((k μ : ℤ) : ZMod (cube4 M μ)) =
    (((0 : SiteZ4) μ : ℤ) : ZMod (cube4 M μ)) + ((k μ : ℤ) : ZMod (cube4 M μ))
  rw [Pi.zero_apply, Int.cast_zero, zero_add]

/-- FOUR CUBES ON AN AXIS UNDER WILSON'S WEIGHT, SU(2). For `t ≥ 2`, an even side
`M ≥ 16 (t³⁴)³⁶`, `β ≥ (t³⁴)³⁰⁰`, the kernel of four cubes at the sites `0`, `t`, `2 t`, `3 t`
of the axis at least `axisFloor / t ^ 16`, and `4 quadPrice ≤ t axisFloor²`: `β⁴` times
Wilson's connected four-point function of the cube field at the four cells of the axis is at
least `axisFloor / (2 t ^ 16)`. -/
theorem su2_axis_fourPoint {M m t : ℕ} [NeZero M] {β : ℝ} (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : 2 ≤ t) (hM : 16 * (t ^ 34) ^ 36 ≤ M) (hb : ((t ^ 34 : ℕ) : ℝ) ^ 300 ≤ β)
    (hker : axisFloor / (t : ℝ) ^ 16 ≤
      kernel4 (ax 0) (ax (t : ℤ)) (ax (2 * (t : ℤ))) (ax (3 * (t : ℤ))))
    (hq : 4 * price4 ≤ (t : ℝ) * axisFloor ^ 2) :
    axisFloor / (2 * (t : ℝ) ^ 16) ≤
      β ^ 4 * kap4 G₂ χ β (cube4 M) (plaqCubeCellField χ)
        (fun i ↦ idxSite (cube4 M) (axisCells t i)) := by
  have hT : 2 ≤ t ^ 34 := ht.trans (Nat.le_self_pow (by norm_num) t)
  have hx : ∀ i : Fin 4, infNormZ4 (axisCells t i) + 1 ≤ 8 * t ^ 34 := fun i => by
    have h1 := axisCells_infNorm_le t i
    have h2 : t ≤ t ^ 34 := Nat.le_self_pow (by norm_num) t
    omega
  have h := Aperanton.FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D.all_quads
    he hm hT hM hb (idxSite (cube4 M) (0 : SiteZ4)) (x := axisCells t) hx
  rw [axisCells_zero, axisCells_one, axisCells_two, axisCells_three, Nat.cast_pow] at h
  have e : (fun i ↦ idxSite (cube4 M) (axisCells t i)) =
      fun i ↦ atSite (idxSite (cube4 M) (0 : SiteZ4)) (axisCells t i) :=
    funext fun i => idxSite_eq_atSite (axisCells t i)
  rw [e]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, β ^ 4 * kap4 G₂ χ β (cube4 M) (plaqCubeCellField χ)
      (fun i ↦ atSite (idxSite (cube4 M) (0 : SiteZ4)) (axisCells t i)) = X := ⟨_, rfl⟩
  rw [hX] at h ⊢
  obtain ⟨Kq, hKq⟩ : ∃ Kq : ℝ,
      kernel4 (ax 0) (ax (t : ℤ)) (ax (2 * (t : ℤ))) (ax (3 * (t : ℤ))) = Kq := ⟨_, rfl⟩
  rw [hKq] at h hker
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℝ, k0 = axisFloor / (t : ℝ) ^ 16 := ⟨_, rfl⟩
  rw [← hk0] at hker
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have hk0pos : 0 < k0 := by
    rw [hk0]
    exact div_pos axisFloor_pos (pow_pos ht0 16)
  have e1 : (t : ℝ) ^ 34 * k0 ^ 2 = (t : ℝ) ^ 2 * axisFloor ^ 2 := by
    rw [hk0, div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 (pow_ne_zero 16 ht0.ne'))]
    ring
  have hTk : 4 * price4 ≤ (t : ℝ) ^ 34 * k0 ^ 2 := by
    rw [e1]
    have h3 : (t : ℝ) * axisFloor ^ 2 ≤ (t : ℝ) ^ 2 * axisFloor ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht1)])
        (sq_nonneg _)
    linarith
  have hT0 : (0 : ℝ) < (t : ℝ) ^ 34 := pow_pos ht0 34
  have h4 : (t : ℝ) ^ 34 * (4 * (X - Kq) ^ 2) ≤ (t : ℝ) ^ 34 * k0 ^ 2 := by linarith
  have h5 : (2 * (X - Kq)) ^ 2 ≤ k0 ^ 2 := by
    have h6 := le_of_mul_le_mul_left h4 hT0
    linarith
  have h7 := (abs_le_of_sq_le_sq' h5 hk0pos.le).1
  have e2 : axisFloor / (2 * (t : ℝ) ^ 16) = k0 / 2 := by
    rw [hk0, div_div, mul_comm]
  rw [e2]
  linarith

/-! ## Section 11. The carries, and the floor of SU(2) from them -/

/-- THE CARRY ON THE AXIS. There are window sizes `t j`, unbounded, with `(t j)¹⁰²⁰⁰ ≤ β j`
from a level on, and one `θ < 1`, such that at infinitely many levels `j`: at all but finitely
many levels `m`, every quadruple of points whose cells at the level `j` are the cells `0`,
`t j`, `2 t j`, `3 t j` of the lattice axis has its four-point function at the level `m` within
`θ` times the size of its value at the level `j` of that value. -/
def FourPointAxisCarry {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ)
    [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (t : ℕ → ℕ) (θ : ℝ), Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 10200 ≤ β_sc j) ∧ θ < 1 ∧
    ∃ᶠ j in atTop, ∀ᶠ m in atTop, ∀ x : SpacetimeN 4,
      (∀ i : Fin 4, cellIdx (twoLoopSpacing ℓ_conf M₁ j) 4 x i = axisCells (t j) i) →
      |torusQuad F ℓ_conf M₁ K β_sc m x - torusQuad F ℓ_conf M₁ K β_sc j x| ≤
        θ * |torusQuad F ℓ_conf M₁ K β_sc j x|

/-- The displacement of the cells of the points `i` and `k` of a quadruple at the spacing
`a`. -/
def cellGap4 (a : ℝ) (x : SpacetimeN 4) (i k : Fin 4) : SiteZ4 :=
  fun μ => cellIdx a 4 x k μ - cellIdx a 4 x i μ

/-- THE CARRY of the four-point function of the rescaled cube field along a schedule, in the
words of `TwoPointCarry`. There are window sizes `t j`, monotone and unbounded, with
`(t j)¹⁰²⁰⁰ ≤ β j` from a level on, and errors `η j → 0`, such that from a level on: if the
cells of every two of the four points are between `t j` and `8 t j - 1` apart at the level `j`,
then at all but finitely many levels `m` the four-point function of the quadruple at the level
`m` is within `η j` times the size of its value at the level `j` of that value. -/
def FourPointCarry {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ)
    [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (t : ℕ → ℕ) (η : ℕ → ℝ), Monotone t ∧ Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 10200 ≤ β_sc j) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ x : SpacetimeN 4,
      (∀ i k : Fin 4, i ≠ k →
        t j ≤ infNormZ4 (cellGap4 (twoLoopSpacing ℓ_conf M₁ j) x i k) ∧
        infNormZ4 (cellGap4 (twoLoopSpacing ℓ_conf M₁ j) x i k) + 1 ≤ 8 * t j) →
      |torusQuad F ℓ_conf M₁ K β_sc m x - torusQuad F ℓ_conf M₁ K β_sc j x| ≤
        η j * |torusQuad F ℓ_conf M₁ K β_sc j x|

/-- The carry gives the carry on the axis, with `θ = 1 / 2`. -/
theorem fourPointAxisCarry_of_carry {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ}
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (h : FourPointCarry F ℓ_conf M₁ K β_sc) : FourPointAxisCarry F ℓ_conf M₁ K β_sc := by
  obtain ⟨t, η, _, httop, hβt, hη, hcar⟩ := h
  have hηhalf : ∀ᶠ j in atTop, η j ≤ 1 / 2 :=
    ((tendsto_order.1 hη).2 (1 / 2) (by norm_num)).mono fun j hj => hj.le
  have ht1 : ∀ᶠ j in atTop, 1 ≤ t j := httop.eventually_ge_atTop 1
  refine ⟨t, 1 / 2, httop, hβt, by norm_num, ?_⟩
  refine ((hcar.and (hηhalf.and ht1)).mono fun j hj => ?_).frequently
  obtain ⟨hj1, hj2, hj3⟩ := hj
  filter_upwards [hj1] with m hm x hx
  have hwin : ∀ i k : Fin 4, i ≠ k →
      t j ≤ infNormZ4 (cellGap4 (twoLoopSpacing ℓ_conf M₁ j) x i k) ∧
      infNormZ4 (cellGap4 (twoLoopSpacing ℓ_conf M₁ j) x i k) + 1 ≤ 8 * t j :=
    fun i k hik => by
      have e : cellGap4 (twoLoopSpacing ℓ_conf M₁ j) x i k =
          axisCells (t j) k - axisCells (t j) i := by
        funext μ
        change cellIdx (twoLoopSpacing ℓ_conf M₁ j) 4 x k μ -
          cellIdx (twoLoopSpacing ℓ_conf M₁ j) 4 x i μ =
            axisCells (t j) k μ - axisCells (t j) i μ
        rw [hx k, hx i]
      rw [e]
      exact axis_window hj3 hik
  exact (hm x hwin).trans (mul_le_mul_of_nonneg_right hj2 (abs_nonneg _))

/-- THE FLOOR OF SU(2) FROM THE CARRY ON THE AXIS. For SU(2) with the fundamental plaquette
function, along couplings with the one-loop relation `log (1 / a m) / β m → 1 / c`, `c > 0`:
the carry on the axis gives the floor `CubeFieldFourPointFloorHyp` of the four-point function
of the cube field. -/
theorem su2_fourPointFloor_of_axisCarry {d : ℕ} (F : FaithfulGaugeCarrier G₂ d)
    (hplaq : F.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / c)))
    (h : FourPointAxisCarry F ℓ_conf M₁ K β_sc) :
    CubeFieldFourPointFloorHyp F ℓ_conf M₁ K β_sc := by
  obtain ⟨t, θ, httop, hβt, hθ, hfreq⟩ := h
  obtain ⟨hapos, _, _, _⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  obtain ⟨R₀, hR₀⟩ := axis_kernel_floor
  have hA2 : 0 < axisFloor ^ 2 := pow_pos axisFloor_pos 2
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (4 * price4 / axisFloor ^ 2)
  have hβ' : ∀ᶠ j in atTop, ((t j ^ 34 : ℕ) : ℝ) ^ 300 ≤ β_sc j := by
    filter_upwards [hβt] with j hj
    calc ((t j ^ 34 : ℕ) : ℝ) ^ 300 = ((t j : ℝ) ^ 34) ^ 300 := by rw [Nat.cast_pow]
      _ = (t j : ℝ) ^ (34 * 300) := (pow_mul _ 34 300).symm
      _ = (t j : ℝ) ^ 10200 := by norm_num
      _ ≤ β_sc j := hj
  have hT : Tendsto (fun j => t j ^ 34) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_self_pow (by norm_num) (t j)) httop
  have hfacts := eventually_coupling_spacing hc hapos hAF hβ' hT
  have hside := eventually_side_of_window K hℓ hβ' hT hfacts
  have hev : ∀ᶠ j in atTop, R₀ ≤ t j ∧ n₁ ≤ t j ∧ 2 ≤ t j ∧
      ((t j ^ 34 : ℕ) : ℝ) ^ 300 ≤ β_sc j ∧
      16 * (t j ^ 34) ^ 36 ≤ twoLoopTorusSide M₁ K j ∧ 1 ≤ j := by
    filter_upwards [httop.eventually_ge_atTop R₀, httop.eventually_ge_atTop n₁,
      httop.eventually_ge_atTop 2, hβ', hside, eventually_ge_atTop 1] with j h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨j₀, hcar, hR, hn, ht2, hb, hM, hj1⟩ := (hfreq.and_eventually hev).exists
  have ht0 : 0 < t j₀ := by omega
  have hker := hR₀ (t j₀) hR
  have hq : 4 * price4 ≤ (t j₀ : ℝ) * axisFloor ^ 2 := by
    have h1 : 4 * price4 ≤ (n₁ : ℝ) * axisFloor ^ 2 := (div_le_iff₀ hA2).mp hn₁
    have h2 : (n₁ : ℝ) ≤ (t j₀ : ℝ) := by exact_mod_cast hn
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hA2.le)
  have hval4 := su2_axis_fourPoint (M := twoLoopTorusSide M₁ K j₀)
    (m := 2 ^ K j₀ * dyadicConfBase M₁ j₀) rfl (two_le_half_side K hj1) ht2 hM hb hker hq
  have hTpos : (0 : ℝ) < ((t j₀ ^ 34 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos ht0 34)
  have hβpos : 0 < β_sc j₀ := lt_of_lt_of_le (pow_pos hTpos 300) hb
  have hfl : 0 < axisFloor / (2 * (t j₀ : ℝ) ^ 16) :=
    div_pos axisFloor_pos (mul_pos two_pos (pow_pos (Nat.cast_pos.mpr ht0) 16))
  have hκ : 0 < kap4 G₂ χ (β_sc j₀) (cube4 (twoLoopTorusSide M₁ K j₀))
      (plaqCubeCellField χ)
      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K j₀)) (axisCells (t j₀) i)) := by
    by_contra hneg
    have h1 := mul_nonneg (pow_pos hβpos 4).le (neg_nonneg.mpr (not_lt.mp hneg))
    linarith
  have hZ : 0 < canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j₀ :=
    (canonicalCubeScale_pos_and_scaling_algebra F.hc_R_pos hapos).1 j₀
  have hval : 0 < torusQuadAt F ℓ_conf M₁ K β_sc j₀ (axisCells (t j₀)) := by
    unfold torusQuadAt
    rw [hplaq]
    exact mul_pos (pow_pos hZ 4) hκ
  exact fourPointFloor_of_level_and_carry F hℓ K j₀ (axisCells (t j₀))
    (axisCells_ne (by omega)) hθ hval hcar

/-- THE FLOOR OF SU(2) FROM THE CARRY. For SU(2) with the fundamental plaquette function, along
couplings with the one-loop relation: `FourPointCarry` gives the floor
`CubeFieldFourPointFloorHyp`. -/
theorem su2_fourPointFloor_of_carry {d : ℕ} (F : FaithfulGaugeCarrier G₂ d)
    (hplaq : F.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / c)))
    (h : FourPointCarry F ℓ_conf M₁ K β_sc) :
    CubeFieldFourPointFloorHyp F ℓ_conf M₁ K β_sc :=
  su2_fourPointFloor_of_axisCarry F hplaq hℓ K hc hAF (fourPointAxisCarry_of_carry F h)

/-- THE FOUR-POINT CONJUNCT FROM THE CARRY, SU(2): the four-point conjunct of
`CoverSpanningCutSetLayer2AHyp`, at one separated test quadruple and one positive floor. -/
theorem su2_hUrs_of_carry {d : ℕ} (F : FaithfulGaugeCarrier G₂ d)
    (hplaq : F.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / c)))
    (h : FourPointCarry F ℓ_conf M₁ K β_sc) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
            β_sc (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ :=
  hUrs_of_cubeFieldFourPointFloor F ℓ_conf M₁ K β_sc
    (su2_fourPointFloor_of_carry F hplaq hℓ K hc hAF h)

/-! ## Section 12. The second input of the end theorem with both carries -/

/-- The bundle `CoverSpanningCutSetLayer2AHyp` with the carries `TwoPointCarry` and
`FourPointCarry` in the places of its two-point clause and of its four-point conjunct. The two
other clauses are those of `CoverSpanningCutSetLayer2AHyp`. -/
def CoverTwoAndFourPointCarryLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
    1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    TwoPointCarry F_sc ℓ_conf M₁ K β_sc ∧
    FourPointCarry F_sc ℓ_conf M₁ K β_sc

/-- THE SECOND INPUT FROM THE TWO CARRIES, SU(2). Along couplings with the one-loop relation,
the bundle with the two carries gives `CoverSpanningCutSetLayer2AHyp` for SU(2) in the
fundamental representation. -/
theorem su2_coverSpanningCutSetLayer2AHyp_of_two_carries
    (L_sc : IsCompactConnectedSimpleLieGroup G₂) (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) (hcR : F_sc.c_R = 4) (hdim : simpleLieDim L_sc = 3)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : CoverTwoAndFourPointCarryLayer2AHyp F_sc ℓ_conf M₁ K β_sc) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hM, huv, huv1, hε₀, hmgf, hmid, h2, h4⟩ := h
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ := su2_hUrs_of_carry F_sc hplaq hℓ K
    (by positivity : (0 : ℝ) < 11 / (24 * π ^ 2) * 4) hAF h4
  exact su2_coverSpanningCutSetLayer2AHyp_of_carry L_sc F_sc hplaq hcR hdim hℓ K hAF
    ⟨C_ann₀, M_mgf, δ_uv, ε₀, T₀, δ4, hC₀, hM, huv, huv1, hε₀, hδ4, hmgf, hmid, h2, hUrs⟩

/-- THE SECOND INPUT FROM THE TWO CARRIES ALONG A TWO-LOOP SCHEDULE, SU(2). Along every
two-loop schedule with `δβ → 0` the bundle with the two carries gives
`CoverSpanningCutSetLayer2AHyp` for SU(2) in the fundamental representation. -/
theorem su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup G₂) (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) (hcR : F_sc.c_R = 4) (hdim : simpleLieDim L_sc = 3)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverTwoAndFourPointCarryLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have h1 := one_loop_relation_twoLoop F_sc hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  have e : (11 / (24 * π ^ 2))⁻¹ / F_sc.c_R = 1 / (11 / (24 * π ^ 2) * 4) := by
    rw [hcR, one_div, mul_inv]
    exact div_eq_mul_inv _ _
  rw [e] at h1
  exact su2_coverSpanningCutSetLayer2AHyp_of_two_carries L_sc F_sc hplaq hcR hdim hℓ K h1 h

end Clause

end
end Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
