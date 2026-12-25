/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D

/-!
# The kernel of a stress cube and two cubes in a cone round the axis

Namespace `Aperanton.KernelOfAStressCubeAndTwoCubesInAConeRoundTheAxis4D`.

## What it binds

The entries of the lattice projection between the faces of two cubes and their limit
numerators `pnum`, `pim` (root 2350), the numerators `tt0`, `pn0` on the axis `0` and the
uniform approach `entry_near_pim` (root 2416), the kernel `stressKernel` of a stress cube and
two cubes with its signed triangle `stress_cycle_upper` and its floor `stressFloor` (root 2451),
and, for SU(2), the third cumulant of two cube fields and a stress cube on the power window
(`stress_cube_cube`, root 2451).

## What it holds

1. THE CONE (`InCone`, `coord_prod_near`, `tt_near`, `pnum_near`). A site lies in the cone of
   the opening `ε` round the axis `0` when each of its three other coordinates is at most `ε`
   times its coordinate `0` in size. For `0 ≤ ε ≤ 1` and a site of the cone:
   `|x_i x_j - kr 0 i · kr 0 j · |x|²| ≤ 3 ε |x|²`, so `|tt i j x - |x|² tt0 i j| ≤ 24 ε |x|²`
   and `|pnum a b x - |x|² pn0 a b| ≤ 96 ε |x|²`: in the cone the limit numerators are within
   `96 ε` of their values on the axis, after the division by `|x|²`.
2. THE ENTRIES IN THE CONE (`fq`, `four_pi_sq_mul_pim`, `cone_entry_abs`). `fq x q p` is the
   scaled entry `4 π² |x|⁴ entry x q p`. For `η > 0` and `96 ε ≤ η / 2` there is `R` such that
   at every site of the cone of sup norm at least `R` every scaled entry is within `η` of the
   numerator `pn0` of the axis.
3. THE KERNEL IN THE CONE (`coneOpening`, `stressKernel_scaled`, `stress_cone_kernel`). With the
   opening `1 / 200000`: there is `R` such that for three sites whose three differences lie in
   the cone and have sup norm at least `R`,
   `(|x₂ - x₁|² |x₃ - x₂|² |x₁ - x₃|²)² · stressKernel x₁ x₂ x₃ ≥ stressFloor`.
4. TWO CUBES AND A STRESS CUBE OF SU(2) IN THE CONE (`su2_cone_stress_third`). For `T ≥ 2`, an
   even side `M ≥ 16 T³⁶`, `β ≥ T³⁰⁰`, three sites of sup norm below `8 T` with the kernel bound
   of 3 and `3 tripleCost 1 6 1 1 · P ≤ 4 stressFloor T³`, `P` the square of the product of the
   three squared distances: `β³` times the third cumulant of the cube fields at the second and
   the third site and the stress field of the cube at the first is at least
   `stressFloor / (2 P)`.

## The constants at the values their hypotheses force

`96 / 200000 = 4.8 · 10⁻⁴`, under `η / 2 = 5 · 10⁻⁴` for `η = 1 / 1000`, the distance from the
numerators that the signed triangle of root 2451 takes (`-24576 + 13824 · 61 / 1000 < -23000`).
The cone of the opening `1 / 200000` has a half opening of about `5 · 10⁻⁶` of a radian in each
of the three directions across the axis. `stressFloor` is about `3.04 · 10⁻⁵`; on the axis `P`
is the fourth power of the product of the three differences and 3 is `stress_axis_kernel` of
root 2451.

## The controls

On the axis every site lies in the cone of every opening, the three bounds of 1 hold with `0`
on the right, and 3 and 4 are the statements of root 2451 on the axis. The opening is used
through `96 ε ≤ η / 2` alone; with `ε = 1 / 100000` the sum `96 ε + η / 2` is above `η`.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`exists_fourPointClause_of_stress_excess`, root 2451;
`StressExcessAtLargeRungs`, root 2489): its third cumulant is a triple sum over the cells of
three test functions, and for test functions supported in thin tubes round three points of the
axis every triple of cells has its three differences in the cone. With the pair of two cube
fields (the same in every direction, root 2354) and the pair of two stress cubes in the cone
(root 2496), 3 holds the sign and the size of every term of that triple sum at the scale of the
lattice; the same kernels are the leading terms at a level of a ladder.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.KernelOfAStressCubeAndTwoCubesInAConeRoundTheAxis4D

noncomputable section

/-! ## Section 1. The cone and the numerators in it -/

section Cone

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
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (tt0 pn0 entry_near_pim)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (sg0 stressKernel stressKernel_eq stress_cycle_upper stressFloor stressFloor_pos)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (normSq_pos_of_infNorm)
open scoped Real

/-- **The cone of the opening `ε` round the axis `0`**: each of the three other coordinates is
    at most `ε` times the coordinate `0` in size. -/
def InCone (ε : ℝ) (x : SiteZ4) : Prop :=
  ∀ μ : Fin 4, μ ≠ 0 → |(x μ : ℝ)| ≤ ε * |(x 0 : ℝ)|

/-- In the cone the product of two coordinates is within `3 ε |x|²` of its value on the
    axis. -/
theorem coord_prod_near {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {x : SiteZ4} (hx : InCone ε x)
    (i j : Fin 4) :
    |(x i : ℝ) * (x j : ℝ) - kr 0 i * kr 0 j * normSq x| ≤ 3 * ε * normSq x := by
  have hQ0 : (x 0 : ℝ) ^ 2 ≤ normSq x := sq_coord_le_normSq x 0
  have hQn : 0 ≤ normSq x := normSq_nonneg x
  have hx0 : 0 ≤ (x 0 : ℝ) ^ 2 := sq_nonneg _
  have hεQ : ε * (x 0 : ℝ) ^ 2 ≤ ε * normSq x := mul_le_mul_of_nonneg_left hQ0 hε0
  have hεQ0 : 0 ≤ ε * normSq x := mul_nonneg hε0 hQn
  have habs : |(x 0 : ℝ)| * |(x 0 : ℝ)| = (x 0 : ℝ) ^ 2 := by rw [← sq, sq_abs]
  have hsq : ∀ μ : Fin 4, μ ≠ 0 → (x μ : ℝ) ^ 2 ≤ ε ^ 2 * (x 0 : ℝ) ^ 2 := fun μ hμ ↦ by
    have h2 : |(x μ : ℝ)| ^ 2 ≤ (ε * |(x 0 : ℝ)|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hx μ hμ) 2
    rw [sq_abs, mul_pow, sq_abs] at h2
    exact h2
  have hcoord : ∀ μ : Fin 4, |(x μ : ℝ)| ≤ |(x 0 : ℝ)| := fun μ ↦ by
    by_cases hμ : μ = 0
    · rw [hμ]
    · exact (hx μ hμ).trans (mul_le_of_le_one_left (abs_nonneg _) hε1)
  have hmix : ∀ μ ν : Fin 4, μ ≠ 0 → |(x μ : ℝ)| * |(x ν : ℝ)| ≤ 3 * ε * normSq x :=
    fun μ ν hμ ↦ by
      calc |(x μ : ℝ)| * |(x ν : ℝ)| ≤ ε * |(x 0 : ℝ)| * |(x 0 : ℝ)| :=
            mul_le_mul (hx μ hμ) (hcoord ν) (abs_nonneg _)
              (mul_nonneg hε0 (abs_nonneg _))
        _ = ε * (x 0 : ℝ) ^ 2 := by rw [mul_assoc, habs]
        _ ≤ 3 * ε * normSq x := by linarith
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · have e : (x i : ℝ) * (x j : ℝ) - kr 0 i * kr 0 j * normSq x =
          -(normSq x - (x 0 : ℝ) ^ 2) := by
        rw [hi, hj, kr_self]
        ring
      have hrest : normSq x - (x 0 : ℝ) ^ 2 ≤ 3 * ε ^ 2 * (x 0 : ℝ) ^ 2 := by
        have e' : normSq x =
            (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 + (x 3 : ℝ) ^ 2 := by
          unfold normSq
          rw [Fin.sum_univ_four]
        have h1 := hsq 1 (by decide)
        have h2 := hsq 2 (by decide)
        have h3 := hsq 3 (by decide)
        rw [e']
        linarith
      have hε2 : ε ^ 2 * (x 0 : ℝ) ^ 2 ≤ ε * (x 0 : ℝ) ^ 2 := by
        have h : ε ^ 2 ≤ ε := by nlinarith
        exact mul_le_mul_of_nonneg_right h hx0
      rw [e, abs_neg, abs_of_nonneg (sub_nonneg.mpr hQ0)]
      linarith
    · have e : (x i : ℝ) * (x j : ℝ) - kr 0 i * kr 0 j * normSq x =
          (x j : ℝ) * (x i : ℝ) := by
        rw [kr_of_ne hj]
        ring
      rw [e, abs_mul]
      exact hmix j i hj
  · have e : (x i : ℝ) * (x j : ℝ) - kr 0 i * kr 0 j * normSq x =
        (x i : ℝ) * (x j : ℝ) := by
      rw [kr_of_ne hi]
      ring
    rw [e, abs_mul]
    exact hmix i j hi

/-- In the cone the numerator of the second derivative of the continuum kernel is within
    `24 ε |x|²` of `|x|²` times its value on the axis. -/
theorem tt_near {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {x : SiteZ4} (hx : InCone ε x)
    (i j : Fin 4) :
    |tt i j x - normSq x * tt0 i j| ≤ 24 * ε * normSq x := by
  have h := coord_prod_near hε0 hε1 hx i j
  have e : tt i j x - normSq x * tt0 i j =
      8 * ((x i : ℝ) * (x j : ℝ) - kr 0 i * kr 0 j * normSq x) := by
    unfold tt tt0
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith

/-- In the cone the limit numerator of an entry is within `96 ε |x|²` of `|x|²` times its
    value on the axis. -/
theorem pnum_near {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {x : SiteZ4} (hx : InCone ε x)
    (a b : Plane) :
    |pnum a b x - normSq x * pn0 a b| ≤ 96 * ε * normSq x := by
  have k : ∀ i j : Fin 4, ∀ u : ℝ, |u| ≤ 24 * ε * normSq x →
      |kr i j * u| ≤ 24 * ε * normSq x := fun i j u hu ↦ by
    rw [abs_mul]
    calc |kr i j| * |u| ≤ 1 * |u| := mul_le_mul_of_nonneg_right (abs_kr_le i j) (abs_nonneg _)
      _ = |u| := one_mul _
      _ ≤ 24 * ε * normSq x := hu
  have k1 := abs_le.mp (k a.1.2 b.1.1 _ (tt_near hε0 hε1 hx b.1.2 a.1.1))
  have k2 := abs_le.mp (k a.1.1 b.1.1 _ (tt_near hε0 hε1 hx b.1.2 a.1.2))
  have k3 := abs_le.mp (k a.1.2 b.1.2 _ (tt_near hε0 hε1 hx b.1.1 a.1.1))
  have k4 := abs_le.mp (k a.1.1 b.1.2 _ (tt_near hε0 hε1 hx b.1.1 a.1.2))
  have e : pnum a b x - normSq x * pn0 a b =
      kr a.1.2 b.1.1 * (tt b.1.2 a.1.1 x - normSq x * tt0 b.1.2 a.1.1) -
        kr a.1.1 b.1.1 * (tt b.1.2 a.1.2 x - normSq x * tt0 b.1.2 a.1.2) -
        kr a.1.2 b.1.2 * (tt b.1.1 a.1.1 x - normSq x * tt0 b.1.1 a.1.1) +
        kr a.1.1 b.1.2 * (tt b.1.1 a.1.2 x - normSq x * tt0 b.1.1 a.1.2) := by
    unfold pnum pn0
    ring
  rw [e, abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]

/-- The scaled entry of the lattice projection at a site: `4 π² |x|⁴ entry x q p`. -/
def fq (x : SiteZ4) (q p : CubeFace4D) : ℝ := 4 * π ^ 2 * normSq x ^ 2 * entry x q p

/-- `4 π²` times the limit of an entry is the limit numerator over `|x|²`. -/
theorem four_pi_sq_mul_pim (a b : Plane) (x : SiteZ4) :
    4 * π ^ 2 * pim a b x = pnum a b x / normSq x := by
  have hpi : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  unfold pim
  rw [← mul_div_assoc, mul_div_mul_left _ _ hpi]

/-- **THE ENTRIES IN THE CONE.** For `η > 0` and an opening `ε` with `96 ε ≤ η / 2` there is
    `R` such that at every site of the cone of sup norm at least `R` every scaled entry is
    within `η` of the limit numerator of the axis. -/
theorem cone_entry_abs {η ε : ℝ} (hη : 0 < η) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεη : 96 * ε ≤ η / 2) :
    ∃ R : ℕ, ∀ x : SiteZ4, InCone ε x → R ≤ infNormZ4 x → ∀ q p : CubeFace4D,
      |fq x q p - pn0 q.1.2 p.1.2| ≤ η := by
  have hpi : (0 : ℝ) < 4 * π ^ 2 := by positivity
  obtain ⟨R, hR⟩ := entry_near_pim (div_pos (half_pos hη) hpi)
  refine ⟨max R 1, fun x hx hinf q p ↦ ?_⟩
  have hQ : 0 < normSq x := normSq_pos_of_infNorm ((le_max_right R 1).trans hinf)
  have h1 := hR x ((le_max_left R 1).trans hinf) q p
  have h2 := pnum_near hε0 hε1 hx q.1.2 p.1.2
  have hp4 := four_pi_sq_mul_pim q.1.2 p.1.2 x
  have e1 : fq x q p - pn0 q.1.2 p.1.2 =
      4 * π ^ 2 * (normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x) +
        (pnum q.1.2 p.1.2 x / normSq x - pn0 q.1.2 p.1.2) := by
    unfold fq
    rw [← hp4]
    ring
  have e2 : pnum q.1.2 p.1.2 x / normSq x - pn0 q.1.2 p.1.2 =
      (pnum q.1.2 p.1.2 x - normSq x * pn0 q.1.2 p.1.2) / normSq x := by
    rw [eq_div_iff hQ.ne', sub_mul, div_mul_cancel₀ _ hQ.ne', mul_comm (normSq x)]
  have b1 : |4 * π ^ 2 * (normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x)| ≤ η / 2 := by
    rw [abs_mul, abs_of_pos hpi, mul_comm]
    calc |normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x| * (4 * π ^ 2)
        ≤ η / 2 / (4 * π ^ 2) * (4 * π ^ 2) := mul_le_mul_of_nonneg_right h1 hpi.le
      _ = η / 2 := div_mul_cancel₀ _ hpi.ne'
  have b2 : |pnum q.1.2 p.1.2 x / normSq x - pn0 q.1.2 p.1.2| ≤ η / 2 := by
    rw [e2, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    calc |pnum q.1.2 p.1.2 x - normSq x * pn0 q.1.2 p.1.2| ≤ 96 * ε * normSq x := h2
      _ ≤ η / 2 * normSq x := mul_le_mul_of_nonneg_right hεη hQ.le
  rw [e1]
  calc |4 * π ^ 2 * (normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x) +
        (pnum q.1.2 p.1.2 x / normSq x - pn0 q.1.2 p.1.2)|
      ≤ |4 * π ^ 2 * (normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x)| +
          |pnum q.1.2 p.1.2 x / normSq x - pn0 q.1.2 p.1.2| := abs_add_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add b1 b2
    _ = η := add_halves η

/-- The opening of the cone in which the kernel keeps its floor. -/
def coneOpening : ℝ := 1 / 200000

/-- The kernel of a stress cube and two cubes at three sites through the scaled entries at
    their three differences. -/
theorem stressKernel_scaled (x₁ x₂ x₃ : SiteZ4) :
    (4 * π ^ 2) ^ 3 *
        (normSq (x₂ - x₁) * normSq (x₃ - x₂) * normSq (x₁ - x₃)) ^ 2 *
        stressKernel x₁ x₂ x₃ =
      -(3 / 36864 : ℝ) * ∑ p : CubeFace4D, ∑ q : CubeFace4D, ∑ u : CubeFace4D,
        sg0 p.1.2 * (fq (x₂ - x₁) p q * fq (x₃ - x₂) q u * fq (x₁ - x₃) u p) := by
  rw [stressKernel_eq]
  simp only [fq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **THE KERNEL OF A STRESS CUBE AND TWO CUBES IN THE CONE.** There is `R` such that for
    three sites whose three differences lie in the cone of the opening `coneOpening` and have
    sup norm at least `R`, the square of the product of the three squared distances times the
    kernel is at least `stressFloor`. -/
theorem stress_cone_kernel : ∃ R : ℕ, ∀ x₁ x₂ x₃ : SiteZ4,
    InCone coneOpening (x₂ - x₁) → InCone coneOpening (x₃ - x₂) →
    InCone coneOpening (x₁ - x₃) → R ≤ infNormZ4 (x₂ - x₁) → R ≤ infNormZ4 (x₃ - x₂) →
    R ≤ infNormZ4 (x₁ - x₃) →
    stressFloor ≤
      (normSq (x₂ - x₁) * normSq (x₃ - x₂) * normSq (x₁ - x₃)) ^ 2 *
        stressKernel x₁ x₂ x₃ := by
  obtain ⟨R, hR⟩ := cone_entry_abs (η := 1 / 1000) (ε := coneOpening) (by norm_num)
    (by unfold coneOpening; norm_num) (by unfold coneOpening; norm_num)
    (by unfold coneOpening; norm_num)
  refine ⟨R, fun x₁ x₂ x₃ c12 c23 c31 h12 h23 h31 => ?_⟩
  have hpi : (0 : ℝ) < (4 * π ^ 2) ^ 3 := by positivity
  have hsum := stress_cycle_upper (η := 1 / 1000) (by norm_num) (by norm_num)
    (hR (x₂ - x₁) c12 h12) (hR (x₃ - x₂) c23 h23) (hR (x₁ - x₃) c31 h31)
  have hK : 3 / 36864 * 23000 ≤ (4 * π ^ 2) ^ 3 *
      (normSq (x₂ - x₁) * normSq (x₃ - x₂) * normSq (x₁ - x₃)) ^ 2 *
      stressKernel x₁ x₂ x₃ := by
    rw [stressKernel_scaled x₁ x₂ x₃]
    linarith [hsum]
  have hfin : stressFloor = 3 / 36864 * 23000 / (4 * π ^ 2) ^ 3 := by
    unfold stressFloor
    ring
  rw [hfin, div_le_iff₀ hpi]
  calc 3 / 36864 * 23000 ≤ (4 * π ^ 2) ^ 3 *
        (normSq (x₂ - x₁) * normSq (x₃ - x₂) * normSq (x₁ - x₃)) ^ 2 *
        stressKernel x₁ x₂ x₃ := hK
    _ = (normSq (x₂ - x₁) * normSq (x₃ - x₂) * normSq (x₁ - x₃)) ^ 2 *
        stressKernel x₁ x₂ x₃ * (4 * π ^ 2) ^ 3 := by ring

end Cone

/-! ## Section 2. Two cubes and a stress cube under Wilson's weight in the cone, SU(2) -/

section Law

open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D

open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D hiding remainder

open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.WeitzenbockLatticeGreenTent4D

open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D

open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D hiding outer
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (Face Plane basis globalProj basis_bound global_norm basis_norm)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (liftFace freeError free_pair planeTile tile_moved)
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D (source_at_sum)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (tile_at)
open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D

open Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D
open Aperanton.GaugeCurvatureDualAndStress4D (plaqStressTensorField)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_nonneg)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (stressKernel stressFloor stressFloor_pos stress_cube_cube)

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "S" => Site4D N

/-- **TWO CUBES AND A STRESS CUBE UNDER WILSON'S WEIGHT, SU(2), AT THREE SITES WITH THE KERNEL
    BOUND.** For `T ≥ 2`, an even side `M ≥ 16 T³⁶`, `β ≥ T³⁰⁰`, three sites of sup norm below
    `8 T` with `stressFloor ≤ P · stressKernel` and `3 tripleCost 1 6 1 1 · P ≤ 4 stressFloor
    T³`, `P` the square of the product of the three squared distances: `β³` times the third
    cumulant of the cube fields at the second and the third site and the stress field of the
    cube at the first is at least `stressFloor / (2 P)`. -/
theorem su2_cone_stress_third {β : ℝ} {m T : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hT : 2 ≤ T)
    (hM : 16 * T ^ 36 ≤ M) (hb : (T : ℝ) ^ 300 ≤ β) (z : S) {x₁ x₂ x₃ : SiteZ4}
    (hb₁ : infNormZ4 x₁ + 1 ≤ 8 * T) (hb₂ : infNormZ4 x₂ + 1 ≤ 8 * T)
    (hb₃ : infNormZ4 x₃ + 1 ≤ 8 * T)
    (hker : stressFloor ≤
      (normSq (x₂ - x₁) * normSq (x₃ - x₂) * normSq (x₁ - x₃)) ^ 2 * stressKernel x₁ x₂ x₃)
    (hwin : 3 * tripleCost 1 6 1 1 *
        (normSq (x₂ - x₁) * normSq (x₃ - x₂) * normSq (x₁ - x₃)) ^ 2 ≤
      4 * stressFloor * (T : ℝ) ^ 3) :
    stressFloor /
        (2 * (normSq (x₂ - x₁) * normSq (x₃ - x₂) * normSq (x₁ - x₃)) ^ 2) ≤
      β ^ 3 * wCum3 χ β N (plaqCubeCellField χ (atSite z x₂))
        (plaqCubeCellField χ (atSite z x₃)) (plaqStressTensorField χ 0 0 (atSite z x₁)) := by
  have h := stress_cube_cube he hm hT hM hb z (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) hb₁ hb₂ hb₃
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P =
      (normSq (x₂ - x₁) * normSq (x₃ - x₂) * normSq (x₁ - x₃)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = β ^ 3 * wCum3 χ β N (plaqCubeCellField χ (atSite z x₂))
      (plaqCubeCellField χ (atSite z x₃))
      (plaqStressTensorField χ 0 0 (atSite z x₁)) := ⟨_, rfl⟩
  obtain ⟨Kv, hKv⟩ : ∃ Kv : ℝ, Kv = stressKernel x₁ x₂ x₃ := ⟨_, rfl⟩
  have hPnn : 0 ≤ P := by
    rw [hP]
    positivity
  rw [← hP, ← hKv] at hker
  rw [← hP] at hwin
  rw [← hX, ← hKv] at h
  rw [← hP, ← hX]
  have hPpos : 0 < P := by
    rcases hPnn.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, zero_mul] at hker
      exact absurd hker (not_le.mpr stressFloor_pos)
  have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT3 : (0 : ℝ) < (T : ℝ) ^ 3 := pow_pos hT0 3
  have h1 : Kv - X ≤ |X - Kv| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have h2 : (T : ℝ) ^ 3 * (Kv - X) ≤ 3 * tripleCost 1 6 1 1 / 8 :=
    (mul_le_mul_of_nonneg_left h1 hT3.le).trans h
  have h4 : P * ((T : ℝ) ^ 3 * (Kv - X)) ≤ P * (3 * tripleCost 1 6 1 1 / 8) :=
    mul_le_mul_of_nonneg_left h2 hPpos.le
  have h3 : (T : ℝ) ^ 3 * (P * (Kv - X)) ≤ (T : ℝ) ^ 3 * (stressFloor / 2) := by
    nlinarith [h4, hwin]
  have h5 : P * (Kv - X) ≤ stressFloor / 2 := le_of_mul_le_mul_left h3 hT3
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * P)]
  nlinarith [h5, hker]

end Law

end

end Aperanton.KernelOfAStressCubeAndTwoCubesInAConeRoundTheAxis4D
