/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
import Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D

/-!
# The third differences of the Green function of `ℤ⁴` and the steps of the projection entries

Namespace `Aperanton.ThirdDifferencesOfTheGreenFunction4D`.

## What it binds

The Green function `green` of the lattice `ℤ⁴` (root 2327) with `neg_lapZ4_green`; its second
differences `dd α β green` with `lapZ4_dd` (root 2334); their limit `tendsto_dd_green` with
`hess` and `abs_hess_le` (root 2344); the entries `entry x q p` of the lattice projection between
two faces of two cubes at the displacement `x` (root 1788) with `entry_eq` (root 2350); the value
and the first difference of a discrete harmonic function at the centre of a box (`pointwise`,
root 1746); `lap_translate` of root 1728 and `offset_bound` of root 1736.

## What it proves

1. `exists_dd_green_bound`: THE SIZE OF THE SECOND DIFFERENCES. There is `C ≥ 0` with
   `|x|⁴ · |dd α β green x| ≤ C` at EVERY site `x` and all `α`, `β` (`|x|⁴` is `normSq x ^ 2`).
2. `lapZ4_dd_green`: a second difference of the Green function is discrete harmonic at every
   site `x` with `infNormZ4 x ≥ 3`.
3. `exists_dd_green_step_bound`: THE THIRD DIFFERENCES. There is `C ≥ 0` such that for all
   `α`, `β`, every direction `i` and every site `x` with `N = infNormZ4 x ≥ 64`:

       N⁵ · |dd α β green (x + e_i) - dd α β green x| ≤ C.

4. `exists_entry_step_bound`: THE STEPS OF THE ENTRIES OF THE LATTICE PROJECTION. There is
   `C ≥ 0` such that for all faces `q`, `p` of a cube, every direction `i` and every displacement
   `x` with `N = infNormZ4 x ≥ 66`:

       N⁵ · |entry (x + e_i) q p - entry x q p| ≤ C.

## From which hypotheses

None.

## The constants at the values the hypotheses force

The constant of statement 1 is the sum over the sixteen pairs `(α, β)` of the larger of `2` and
the largest value of `|x|⁴ |dd α β green x|` on a finite set of sites that the limit of root 2344
leaves out; no value is given for it. With `C₁` that constant, the constant of statement 3 is
`408 · 1024 · 32768 · C₁` (about `1.4 · 10¹⁰ C₁`) and that of statement 4 is `128` times it. The
true sizes are of the order one (the second derivatives of `1 / (4 π² |x|²)` times `|x|⁴` are at
most one in size).

## The controls

At `x = 0` statement 1 reads `0 ≤ C`. The bound of statement 3 falls with the FIFTH power of the
distance and the entries themselves with the fourth (root 1830, `global_projection_entry_decay`):
a displacement moved by `s` steps changes an entry by at most `C s / N⁵`, a share `s / N` of its
size. Statement 2 fails at the sites next to the origin, where the Laplacian of the Green
function is not zero.

## The field it works towards

The covariance of the Gaussian part of the weight of a level against the entry of the lattice
projection at a separation (the member `cov_leading` of the class of a level,
`hand_20261210b/proofplan_1219/vf/LEVEL_CLASS_STRUCTURE_1224.md` section 4), which the two-point
clause and the four-point conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371) read at every
level: the pulled sources of two observables are spread over cubes of the side of the order
`2^J` at the distance `2^J D`, and statement 4 moves every entry to the two centres at the cost
of a share of the order `1 / D`.

## The row

Root 2334 writes an entry of the lattice projection as second differences of the Green
function; root 2339 compares them with the second differences of the continuum kernel; root 2344
gives their limit at large distance, at a fixed shift; root 2350 gives the limit of an entry and
of the pair kernel; root 1830 gives the fall of an entry with the fourth power of the distance
(from Wilson's law of SU(2)); root 1759 bounds the differences of a harmonic two-form inside a
box by its norm. A search of the statement index of 2026-12-22 23:22 (356,371 statements) by the
conclusion (`globalProj`, `pairKernel`, `entry x`, `dd ... green`: 55 statements of the
library, each read) finds no bound of a difference of two entries, or of a third difference of
the Green function, with the fifth power of the distance.

## The proofs

Statement 1: the limit of root 2344 at the shift zero leaves out finitely many sites, where the
largest value is taken. Statement 2: the Laplacian commutes with the second difference, and the
Laplacian of the Green function is zero away from the origin. Statement 3: the function
`z ↦ dd α β green (x + z)` is harmonic on the box of the radius `8 d + 1` about the origin,
`d = N / 16`, and by statement 1 the sum of its squares over that box is at most
`(1024 C₁ / N²)²`; the bound of the first difference of a harmonic function at the centre
(`pointwise` of root 1746) gives `d³ |f (e_i) - f 0| ≤ 408 · 1024 C₁ / N²`. Statement 4: the four
terms of `entry_eq`, each with a coefficient `0` or `1`, at the displacement moved by the
difference of two offsets.
-/

namespace Aperanton.ThirdDifferencesOfTheGreenFunction4D

open Filter
open Aperanton.ContinuumO4Restoration4D (CubeFace4D)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (offset lap_translate)
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (offset_bound)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
  (green neg_lapZ4_green)
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
  (dd lapZ4_dd)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_nonneg sq_infNorm_le_normSq natAbs_le_infNorm)
open Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
  (hess abs_hess_le tendsto_dd_green kr abs_kr_le)
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D (entry_eq)
open Aperanton.InteriorGradientOfADiscreteHarmonicFunctionInFourDimensions (pointwise)
open scoped Topology

set_option autoImplicit false
noncomputable section

/-- Closes an equality of fractions. -/
local macro "fsr" : tactic =>
  `(tactic| first | (field_simp; done) | (field_simp; ring; done) | (ring; done))

/-! ## The sup norm of a sum, and a step from the origin -/

theorem infNormZ4_le_iff (x : SiteZ4) (K : ℕ) :
    infNormZ4 x ≤ K ↔ ∀ μ : Fin 4, (x μ).natAbs ≤ K := by
  unfold infNormZ4
  rw [Finset.sup_le_iff]
  exact ⟨fun h μ => h μ (Finset.mem_univ μ), fun h μ _ => h μ⟩

/-- The sup norm of a site is at most that of its sum with a second site plus that of the
second. -/
theorem infNormZ4_le_add_of_add (x z : SiteZ4) :
    infNormZ4 x ≤ infNormZ4 (x + z) + infNormZ4 z := by
  rw [infNormZ4_le_iff]
  intro μ
  have h1 := natAbs_le_infNorm (x + z) μ
  have h2 := natAbs_le_infNorm z μ
  rw [Pi.add_apply] at h1
  omega

theorem add_shiftZ4_zero (x : SiteZ4) (i : Fin 4) : x + shiftZ4 0 i = shiftZ4 x i := by
  funext ρ
  simp only [shiftZ4, Pi.add_apply, Pi.zero_apply, zero_add]

theorem shiftZ4_add_right (x δ : SiteZ4) (i : Fin 4) : shiftZ4 x i + δ = shiftZ4 (x + δ) i := by
  funext ρ
  simp only [shiftZ4, Pi.add_apply]
  ring

/-- The number of the sites of a box of the lattice. -/
theorem card_boxZ4 (K : ℕ) : (boxZ4 K).card = (2 * K + 1) ^ 4 := by
  unfold boxZ4
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

/-! ## Three steps of arithmetic -/

theorem size_arith {C D Q a : ℝ} (hD : 0 < D) (hQ : (D / 4) ^ 2 ≤ Q) (h : Q ^ 2 * a ≤ C)
    (ha : 0 ≤ a) : a ≤ 256 * C / D ^ 4 := by
  have hQ2 : D ^ 4 / 256 ≤ Q ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (D / 4) ^ 2) hQ 2
    have e : ((D / 4) ^ 2) ^ 2 = D ^ 4 / 256 := by ring
    rw [e] at h1
    exact h1
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < D ^ 4)]
  have h2 := mul_le_mul_of_nonneg_right hQ2 ha
  linarith

theorem sum_arith {C D n : ℝ} (hD : 0 < D) (hn : n ≤ 16 * D ^ 4) :
    n * (256 * C / D ^ 4) ^ 2 ≤ (1024 * C / D ^ 2) ^ 2 := by
  have hD' : D ≠ 0 := hD.ne'
  have e : (1024 * C / D ^ 2) ^ 2 = 16 * D ^ 4 * (256 * C / D ^ 4) ^ 2 := by fsr
  rw [e]
  exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)

theorem step_arith {C D d B Δ : ℝ} (hD : 0 < D) (hd : D ≤ 32 * d)
    (hB : B = 1024 * C / D ^ 2) (h : d ^ 3 * Δ ≤ 408 * B) (hΔ : 0 ≤ Δ) :
    D ^ 5 * Δ ≤ 408 * 1024 * 32768 * C := by
  have hD' : D ≠ 0 := hD.ne'
  have hd3 : D ^ 3 ≤ 32768 * d ^ 3 := by
    have h1 := pow_le_pow_left₀ hD.le hd 3
    have e : (32 * d) ^ 3 = 32768 * d ^ 3 := by ring
    rw [e] at h1
    exact h1
  have h2 : D ^ 3 * Δ ≤ 32768 * (408 * B) := by
    have h3 := mul_le_mul_of_nonneg_right hd3 hΔ
    linarith
  have h4 : D ^ 2 * (D ^ 3 * Δ) ≤ D ^ 2 * (32768 * (408 * B)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e1 : D ^ 2 * (D ^ 3 * Δ) = D ^ 5 * Δ := by ring
  have h5 : D ^ 2 * (1024 * C / D ^ 2) = 1024 * C := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hD')]
  have e2 : D ^ 2 * (32768 * (408 * B)) = 408 * 1024 * 32768 * C := by
    rw [hB]
    calc D ^ 2 * (32768 * (408 * (1024 * C / D ^ 2)))
        = 32768 * 408 * (D ^ 2 * (1024 * C / D ^ 2)) := by ring
      _ = 408 * 1024 * 32768 * C := by rw [h5]; ring
  rw [e1, e2] at h4
  exact h4

theorem abs_four (A B C D : ℝ) : |A - B - C + D| ≤ |A| + |B| + |C| + |D| := by
  have h1 := abs_add_le (A - B - C) D
  have h2 := abs_sub (A - B) C
  have h3 := abs_sub A B
  linarith

/-! ## The size of the second differences of the Green function -/

theorem exists_dd_green_bound_one (α β : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : SiteZ4, normSq x ^ 2 * |dd α β green x| ≤ C := by
  have h : Tendsto (fun x : SiteZ4 => normSq x ^ 2 * dd α β green x - hess α β x) cofinite
      (𝓝 0) := by
    simpa using tendsto_dd_green α β 0
  have h1 : ∀ᶠ x : SiteZ4 in cofinite,
      |normSq x ^ 2 * dd α β green x - hess α β x| < 1 := by
    have h2 := (Metric.tendsto_nhds.mp h) 1 one_pos
    simpa [Real.dist_eq] using h2
  rw [Filter.eventually_cofinite] at h1
  obtain ⟨M, hM⟩ := (h1.image fun x : SiteZ4 => normSq x ^ 2 * |dd α β green x|).bddAbove
  refine ⟨max 2 M, le_max_of_le_left (by norm_num), fun x => ?_⟩
  by_cases hx : |normSq x ^ 2 * dd α β green x - hess α β x| < 1
  · have h2 := abs_hess_le α β x
    have h3 := abs_sub_abs_le_abs_sub (normSq x ^ 2 * dd α β green x) (hess α β x)
    have h4 : |normSq x ^ 2 * dd α β green x| ≤ 2 := by linarith
    rw [abs_mul, abs_of_nonneg (pow_nonneg (normSq_nonneg x) 2)] at h4
    exact h4.trans (le_max_left _ _)
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)

/-- **THE SIZE OF THE SECOND DIFFERENCES OF THE GREEN FUNCTION.** One constant bounds the fourth
power of the distance times every second difference of the Green function of `ℤ⁴`, at every
site. -/
theorem exists_dd_green_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α β : Fin 4) (x : SiteZ4), normSq x ^ 2 * |dd α β green x| ≤ C := by
  choose C hC0 hC using exists_dd_green_bound_one
  refine ⟨∑ α, ∑ β, C α β,
    Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => hC0 α β, fun α β x => ?_⟩
  refine (hC α β x).trans ?_
  have h1 : C α β ≤ ∑ β', C α β' :=
    Finset.single_le_sum (f := fun β' => C α β') (fun β' _ => hC0 α β') (Finset.mem_univ β)
  have h2 : (∑ β', C α β') ≤ ∑ α', ∑ β', C α' β' :=
    Finset.single_le_sum (f := fun α' => ∑ β', C α' β')
      (fun α' _ => Finset.sum_nonneg fun β' _ => hC0 α' β') (Finset.mem_univ α)
  exact h1.trans h2

/-! ## A second difference of the Green function is harmonic away from the origin -/

theorem lapZ4_green_eq_zero {z : SiteZ4} (hz : 1 ≤ infNormZ4 z) : lapZ4 green z = 0 := by
  have h := neg_lapZ4_green z
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 : infNormZ4 (0 : SiteZ4) ≤ 0 := (infNormZ4_le_iff 0 0).mpr fun μ => by simp
    rw [h0] at hz
    omega
  rw [ite_eq_right hz0] at h
  linarith

theorem lapZ4_dd_green (α β : Fin 4) {x : SiteZ4} (hx : 3 ≤ infNormZ4 x) :
    lapZ4 (dd α β green) x = 0 := by
  have h1 := (infNormZ4_shift_le (shiftZ4 x α) α).2
  rw [unshiftZ4_shiftZ4] at h1
  have h2 := (infNormZ4_shift_le (unshiftZ4 x β) β).1
  rw [shiftZ4_unshiftZ4] at h2
  have h3 := (infNormZ4_shift_le (unshiftZ4 (shiftZ4 x α) β) β).1
  rw [shiftZ4_unshiftZ4] at h3
  rw [lapZ4_dd]
  unfold dd
  rw [lapZ4_green_eq_zero (z := shiftZ4 x α) (by omega),
    lapZ4_green_eq_zero (z := unshiftZ4 (shiftZ4 x α) β) (by omega),
    lapZ4_green_eq_zero (z := x) (by omega),
    lapZ4_green_eq_zero (z := unshiftZ4 x β) (by omega)]
  ring

/-! ## The third differences of the Green function -/

/-- **THE THIRD DIFFERENCES OF THE GREEN FUNCTION OF `ℤ⁴`.** One constant bounds the fifth power
of the distance times the change of every second difference of the Green function over one step
of the lattice, at every site at least `64` from the origin in the sup norm. -/
theorem exists_dd_green_step_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α β : Fin 4) (x : SiteZ4) (i : Fin 4), 64 ≤ infNormZ4 x →
      (infNormZ4 x : ℝ) ^ 5 * |dd α β green (shiftZ4 x i) - dd α β green x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_dd_green_bound
  refine ⟨408 * 1024 * 32768 * C, mul_nonneg (by norm_num) hC0, ?_⟩
  intro α β x i hD
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = infNormZ4 x := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = D / 16 := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by omega
  have hd16 : 16 * d ≤ D := by omega
  have hd32 : D ≤ 32 * d := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    have h : 0 < D := by omega
    exact_mod_cast h
  have hfar : ∀ z ∈ boxZ4 (8 * d + 1),
      D ≤ 4 * infNormZ4 (x + z) ∧ 3 ≤ infNormZ4 (x + z) := by
    intro z hz
    have hz' := (mem_boxZ4_iff _ _).mp hz
    have h1 := infNormZ4_le_add_of_add x z
    rw [← hDdef] at h1
    constructor <;> omega
  have hl : ∀ z ∈ boxZ4 (8 * d + 1), lapZ4 (fun w => dd α β green (x + w)) z = 0 := by
    intro z hz
    rw [lap_translate (dd α β green) x z]
    exact lapZ4_dd_green α β (hfar z hz).2
  have hfz : ∀ z ∈ boxZ4 (8 * d + 1),
      dd α β green (x + z) ^ 2 ≤ (256 * C / (D : ℝ) ^ 4) ^ 2 := by
    intro z hz
    have hq4 := (hfar z hz).1
    have hb := hC α β (x + z)
    have hQ : ((D : ℝ) / 4) ^ 2 ≤ normSq (x + z) := by
      have h1 := sq_infNorm_le_normSq (x + z)
      have h2 : (D : ℝ) ≤ 4 * (infNormZ4 (x + z) : ℝ) := by exact_mod_cast hq4
      have h3 : (D : ℝ) / 4 ≤ (infNormZ4 (x + z) : ℝ) := by linarith
      exact (pow_le_pow_left₀ (by positivity) h3 2).trans h1
    have ha := size_arith hDpos hQ hb (abs_nonneg _)
    rw [← sq_abs (dd α β green (x + z))]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hs : ∑ z ∈ boxZ4 (8 * d + 1), dd α β green (x + z) ^ 2 ≤
      (1024 * C / (D : ℝ) ^ 2) ^ 2 := by
    have h1 := Finset.sum_le_card_nsmul _ _ _ hfz
    rw [nsmul_eq_mul, card_boxZ4] at h1
    refine h1.trans (sum_arith hDpos ?_)
    have h2 : ((2 * (8 * d + 1) + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
      have h : 2 * (8 * d + 1) + 1 ≤ 2 * D := by omega
      exact_mod_cast h
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 4
    have e : (2 * (D : ℝ)) ^ 4 = 16 * (D : ℝ) ^ 4 := by ring
    rw [e] at h3
    push_cast
    push_cast at h3
    exact h3
  have hB : (0 : ℝ) ≤ 1024 * C / (D : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hC0) (by positivity)
  have hp := (pointwise (f := fun w => dd α β green (x + w)) hd1 hl hB hs).2 i
  have hstep : fwdDiffZ4 i (fun w => dd α β green (x + w)) 0 =
      dd α β green (shiftZ4 x i) - dd α β green x := by
    change dd α β green (x + shiftZ4 0 i) - dd α β green (x + 0) = _
    rw [add_shiftZ4_zero, add_zero]
  rw [hstep] at hp
  have hd32' : (D : ℝ) ≤ 32 * (d : ℝ) := by exact_mod_cast hd32
  exact step_arith hDpos hd32' rfl hp (abs_nonneg _)

/-! ## The steps of the entries of the lattice projection -/

/-- **THE STEPS OF THE ENTRIES OF THE LATTICE PROJECTION.** One constant bounds the fifth power of
the distance times the change of every entry of the lattice projection between two faces of two
cubes when the displacement of the cubes moves by one step of the lattice, at every displacement
at least `66` in the sup norm. -/
theorem exists_entry_step_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q p : CubeFace4D) (x : SiteZ4) (i : Fin 4), 66 ≤ infNormZ4 x →
      (infNormZ4 x : ℝ) ^ 5 * |entry (shiftZ4 x i) q p - entry x q p| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_dd_green_step_bound
  refine ⟨128 * C, mul_nonneg (by norm_num) hC0, ?_⟩
  intro q p x i hx
  obtain ⟨δ, hδ⟩ : ∃ δ : SiteZ4, δ = offset p - offset q := ⟨_, rfl⟩
  have hδ2 : infNormZ4 δ ≤ 2 := by
    rw [infNormZ4_le_iff]
    intro μ
    have h1 := (natAbs_le_infNorm (offset p) μ).trans (offset_bound p)
    have h2 := (natAbs_le_infNorm (offset q) μ).trans (offset_bound q)
    rw [hδ, Pi.sub_apply]
    omega
  have hadd := infNormZ4_le_add_of_add x δ
  have hxδ : 64 ≤ infNormZ4 (x + δ) := by omega
  have h2 : (infNormZ4 x : ℝ) ^ 5 ≤ 32 * (infNormZ4 (x + δ) : ℝ) ^ 5 := by
    have h3 : infNormZ4 x ≤ 2 * infNormZ4 (x + δ) := by omega
    have h4 : (infNormZ4 x : ℝ) ≤ 2 * (infNormZ4 (x + δ) : ℝ) := by exact_mod_cast h3
    have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 5
    have e : (2 * (infNormZ4 (x + δ) : ℝ)) ^ 5 = 32 * (infNormZ4 (x + δ) : ℝ) ^ 5 := by ring
    rw [e] at h5
    exact h5
  have t : ∀ (c : ℝ) (α β : Fin 4), |c| ≤ 1 →
      (infNormZ4 x : ℝ) ^ 5 *
        |c * dd α β green (shiftZ4 (x + δ) i) - c * dd α β green (x + δ)| ≤ 32 * C := by
    intro c α β hc
    have h1 := hC α β (x + δ) i hxδ
    rw [← mul_sub, abs_mul]
    have h3 : |c| * |dd α β green (shiftZ4 (x + δ) i) - dd α β green (x + δ)| ≤
        |dd α β green (shiftZ4 (x + δ) i) - dd α β green (x + δ)| :=
      mul_le_of_le_one_left (abs_nonneg _) hc
    have h4 := mul_le_mul h2 h3 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 5))
    have e : 32 * (infNormZ4 (x + δ) : ℝ) ^ 5 *
        |dd α β green (shiftZ4 (x + δ) i) - dd α β green (x + δ)| =
          32 * ((infNormZ4 (x + δ) : ℝ) ^ 5 *
            |dd α β green (shiftZ4 (x + δ) i) - dd α β green (x + δ)|) := by ring
    rw [e] at h4
    linarith
  have t1 := t (kr q.1.2.1.2 p.1.2.1.1) p.1.2.1.2 q.1.2.1.1 (abs_kr_le _ _)
  have t2 := t (kr q.1.2.1.1 p.1.2.1.1) p.1.2.1.2 q.1.2.1.2 (abs_kr_le _ _)
  have t3 := t (kr q.1.2.1.2 p.1.2.1.2) p.1.2.1.1 q.1.2.1.1 (abs_kr_le _ _)
  have t4 := t (kr q.1.2.1.1 p.1.2.1.2) p.1.2.1.1 q.1.2.1.2 (abs_kr_le _ _)
  have e4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : ℝ,
      a1 - a2 - a3 + a4 - (b1 - b2 - b3 + b4) = a1 - b1 - (a2 - b2) - (a3 - b3) + (a4 - b4) := by
    intro a1 a2 a3 a4 b1 b2 b3 b4
    ring
  rw [entry_eq, entry_eq, ← hδ, shiftZ4_add_right, e4]
  refine (mul_le_mul_of_nonneg_left (abs_four _ _ _ _)
    (pow_nonneg (Nat.cast_nonneg _) 5)).trans ?_
  rw [mul_add, mul_add, mul_add]
  linarith

end

end Aperanton.ThirdDifferencesOfTheGreenFunction4D
