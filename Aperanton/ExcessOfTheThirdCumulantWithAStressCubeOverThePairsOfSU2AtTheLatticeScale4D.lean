/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D

/-!
# The excess of the third cumulant of two cubes and a stress cube of SU(2) over its pairs

The inequality is at the scale of the lattice, for Wilson's weight, with no hypothesis.

Namespace `Aperanton.ExcessOfTheThirdCumulantWithAStressCubeOverThePairsOfSU2AtTheLatticeScale4D`.

## What it binds

The pair of two cube fields of SU(2) at the scale of the lattice with its constant
`1 / (16 π⁴)` (`su2_cube_pair_law`, root 2354), the pair of two stress cubes with its size and
its sign in the cone of the axis (`su2_stress_pair_abs`, `su2_stress_pair_cone`, root 2496),
the third cumulant of two cube fields and a stress cube on the axis with the floor
`stressFloor` of its kernel (`stress_axis_kernel`, `su2_axis_stress_third`, root 2451), and
the sites of the axis `ax` (root 2416).

## What it holds

1. THE EXCESS FROM THE BOUNDS OF THE PAIRS AND OF THE THIRD CUMULANT, IN THE UNITS OF THE
   COUPLING (`scaled_excess`). For real numbers `A`, `B`, `C`, `C'`, `Dd`, `Kk` (two pairs of
   a field with itself, the two mixed pairs, the pair of the third field with itself, the third
   cumulant, each times its power of the coupling), positive `u`, `v`, `w`, `P`, a constant
   `α ≥ 0` and a floor `Fl ≥ 0` with `Fl² = cf² α³`: if `A B u ≤ lam² α²`,
   `C C' v ≤ lam² α²`, `0 ≤ Dd`, `Dd w ≤ 10 α`, `Fl ≤ 2 P Kk`, `δ' v = κ ≥ 0` and
   `40 P² (κ u + lam² (u + v)) ≤ cf² u v w`, then
   `(δ' α² + A B + C C') Dd ≤ Kk²`.
2. THE CONSTANT AND THE FLOOR (`cubePairConst`, `stressFloor_sq`). With
   `cubePairConst = 1 / (16 π⁴)`: `stressFloor² = (3 / 36864 · 23000)² cubePairConst³`; the
   comparison of 1 holds no power of `π`.
3. THE GEOMETRY ON THE AXIS (`excess_geometry`). For `s > 0`, `3 s / 2 ≤ p`, `3 s ≤ q`,
   `2 s ≤ r ≤ 3 s`: the last hypothesis of 1 holds at `u = p⁸ q⁸`, `v = r¹⁶`, `w = p⁸`,
   `P = (p s r)⁴`, `κ = 1`, `lam = 101 / 100`, `cf = 3 / 36864 · 23000`.
4. THE PAIRS AT TWO POSITIONS OF THE AXIS (`ax_add`, `atSite_ax_step`, `axis_cube_pair`,
   `axis_stress_pair`). For the cube fields and the stress fields `T₀₀` of the cubes at the
   positions `i`, `j` of the axis `0` from a site `w`, on the power window of the parameter
   `t` with `t ≤ |j - i| ≤ 8 t - 1`: `(j - i)⁸ β²` times the covariance of the two cube fields
   is within `ε` of `cubePairConst`, and `(j - i)⁸ β²` times the covariance of the two stress
   fields lies between `5 cubePairConst` and `10 cubePairConst`.
5. THE EXCESS AT THE SCALE OF THE LATTICE (`su2_lattice_excess`). There is `T₀` such that for
   `t ≥ T₀`, `T ≥ t`, an even side `M = 2 m ≥ 16 T³⁶`, `β ≥ T³⁰⁰` and
   `3 tripleCost 1 6 1 1 ((2 t - 1) t (3 t - 1))⁴ ≤ 4 stressFloor T³`, for every site `w`, with
   `a`, `b` the covariances of the cube fields at the positions `1 - t`, `t` and `1 - 2 t`,
   `2 t`, with `c`, `c'` those at `1 - t`, `2 t` and `1 - 2 t`, `t`, with `d` the covariance
   of the stress fields at `1 - t`, `t`, and `k` the third cumulant of the cube fields at
   `1 - t`, `1 - 2 t` and the stress field at `t`:
   `0 < β² d` and
   `(cubePairConst² / (3 t - 1)¹⁶ + (β² a) (β² b) + (β² c) (β² c')) (β² d) ≤ (β³ k)²`.

## The positions

The map `p ↦ 1 - p` of the positions is the reflection of the time of a cell from a site `w`
with the time `-1`. The six numbers of 5 are the numbers of the excess of the third cumulant
with the stress field for the cube fields of the cells at the positions `t` and `2 t` and the
stress cube at the position `t`: the pairs of a field with its reflection, the mixed pairs, and
the third cumulant of the two reflected cube fields with the stress cube. Dividing 5 by `β⁶`
gives `(δ + a b + c c') d ≤ k²` with `δ = cubePairConst² / (β⁴ (3 t - 1)¹⁶)`.

## The constants at the values their hypotheses force

`stressFloor² = 3.5034 cubePairConst³` (`(3 / 36864 · 23000)² = 3.50343`, above `7 / 2`). In 3
the left side is at most `40 (2.0201 / 256 + 1.0201 · 256 / 6561) = 1.9078` times
`p¹⁶ q⁸ r¹⁶`, against `3.5034` on the right: the room is `1.83`. With the exact kernels on the
axis (`9 / (16 π⁴)` for the stress pair in the place of the bound `10`, the floor `24576` in
the place of `23000` and no half) the ratio of the square of the third cumulant to
`(a b + c c') d` tends to `817.8` at these positions; the bounds of 5 keep a factor `1.83`
after `δ`. The hypothesis on `tripleCost` holds for `T` of the order of `t⁴`.

## The controls

At `lam = 2` (the pairs known within their own size) the left side of 3 is `6.9` times
`p¹⁶ q⁸ r¹⁶` and 3 fails: the pairs are needed within a hundredth. With the cube fields at the
positions `t` and `t` (one field twice) the pair `c` is the pair `a`, `a b + c c' = 2 a²` is
of the order `t⁻¹⁶` and the third cumulant of the order `t⁻⁸` against the stress pair `t⁻⁸`:
the two distinct positions are what makes the triangle short on one side.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`exists_fourPointClause_of_stress_excess`, root 2451;
`StressExcessAtLargeRungs`, root 2489): 5 is that inequality for Wilson's weight at the scale
of the lattice, for single cells, from theorems alone; 1 is the step that turns the laws of the
pairs and of the third cumulant into the excess, in the units of any stiffness, and is what the
same inequality at a level of a ladder reads once its pairs and its third cumulant stand with
their leading terms.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.ExcessOfTheThirdCumulantWithAStressCubeOverThePairsOfSU2AtTheLatticeScale4D

noncomputable section

/-! ## Section 1. The excess from the bounds of the pairs and of the third cumulant -/

section Numbers

open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (stressFloor stressFloor_pos)
open scoped Real

/-- **THE EXCESS IN THE UNITS OF THE COUPLING.** From the bounds of the two pairs of a field
    with itself (`A B u ≤ lam² α²`), of the two mixed pairs (`C C' v ≤ lam² α²`), of the pair
    of the third field (`0 ≤ Dd`, `Dd w ≤ 10 α`), the floor of the third cumulant
    (`Fl ≤ 2 P Kk` with `Fl² = cf² α³`) and the comparison of the distances
    `40 P² (κ u + lam² (u + v)) ≤ cf² u v w` with `δ' v = κ`:
    `(δ' α² + A B + C C') Dd ≤ Kk²`. -/
theorem scaled_excess {A B C C' Dd Kk δ' κ lam α cf u v w P Fl : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hP : 0 < P) (hα : 0 ≤ α) (hκ0 : 0 ≤ κ)
    (hFl0 : 0 ≤ Fl) (hFl : Fl ^ 2 = cf ^ 2 * α ^ 3) (hκ : δ' * v = κ)
    (hAB : A * B * u ≤ lam ^ 2 * α ^ 2) (hCC : C * C' * v ≤ lam ^ 2 * α ^ 2)
    (hD0 : 0 ≤ Dd) (hD : Dd * w ≤ 10 * α) (hK : Fl ≤ 2 * P * Kk)
    (hG : 40 * P ^ 2 * (κ * u + lam ^ 2 * (u + v)) ≤ cf ^ 2 * (u * v * w)) :
    (δ' * α ^ 2 + A * B + C * C') * Dd ≤ Kk ^ 2 := by
  have hY0 : 0 ≤ κ * u + lam ^ 2 * (u + v) :=
    add_nonneg (mul_nonneg hκ0 hu.le) (mul_nonneg (sq_nonneg lam) (add_pos hu hv).le)
  have h1 : (δ' * α ^ 2 + A * B + C * C') * (u * v) ≤
      α ^ 2 * (κ * u + lam ^ 2 * (u + v)) := by
    have e1 := mul_le_mul_of_nonneg_right hAB hv.le
    have e2 := mul_le_mul_of_nonneg_right hCC hu.le
    have e3 : δ' * α ^ 2 * (u * v) = α ^ 2 * (κ * u) := by
      rw [← hκ]
      ring
    linarith [e1, e2, e3]
  have hDw0 : 0 ≤ Dd * w := mul_nonneg hD0 hw.le
  have hαY : 0 ≤ α ^ 2 * (κ * u + lam ^ 2 * (u + v)) := mul_nonneg (sq_nonneg α) hY0
  have h2 : (δ' * α ^ 2 + A * B + C * C') * (u * v) * (Dd * w) ≤
      α ^ 2 * (κ * u + lam ^ 2 * (u + v)) * (10 * α) :=
    (mul_le_mul_of_nonneg_right h1 hDw0).trans (mul_le_mul_of_nonneg_left hD hαY)
  have huvw : 0 < u * v * w := mul_pos (mul_pos hu hv) hw
  have h4P : (0 : ℝ) < 4 * P ^ 2 := mul_pos (by norm_num) (pow_pos hP 2)
  have h3 : (δ' * α ^ 2 + A * B + C * C') * Dd * (4 * P ^ 2) * (u * v * w) ≤
      cf ^ 2 * α ^ 3 * (u * v * w) := by
    have h4 := mul_le_mul_of_nonneg_left hG (pow_nonneg hα 3)
    have h5 := mul_le_mul_of_nonneg_left h2 h4P.le
    linarith [h4, h5]
  have h6 : (δ' * α ^ 2 + A * B + C * C') * Dd * (4 * P ^ 2) ≤ cf ^ 2 * α ^ 3 :=
    le_of_mul_le_mul_right h3 huvw
  have h7 : Fl ^ 2 ≤ (2 * P * Kk) ^ 2 := pow_le_pow_left₀ hFl0 hK 2
  have h8 : (δ' * α ^ 2 + A * B + C * C') * Dd * (4 * P ^ 2) ≤ Kk ^ 2 * (4 * P ^ 2) := by
    rw [← hFl] at h6
    linarith [h6, h7]
  exact le_of_mul_le_mul_right h8 h4P

/-- **The constant of the pair of two cube fields of SU(2)**: `1 / (16 π⁴)`. -/
def cubePairConst : ℝ := 1 / (16 * π ^ 4)

theorem cubePairConst_pos : 0 < cubePairConst := by
  unfold cubePairConst
  positivity

/-- The square of the floor of the kernel of a stress cube and two cubes is `3.5034` times the
    cube of the constant of the pair: no power of `π` stands between them. -/
theorem stressFloor_sq :
    stressFloor ^ 2 = (3 / 36864 * 23000) ^ 2 * cubePairConst ^ 3 := by
  unfold stressFloor cubePairConst
  ring

/-- **THE GEOMETRY ON THE AXIS.** For `s > 0`, `3 s / 2 ≤ p`, `3 s ≤ q`, `2 s ≤ r ≤ 3 s`, the
    comparison of the distances of `scaled_excess` holds at `u = p⁸ q⁸`, `v = r¹⁶`, `w = p⁸`,
    `P = (p s r)⁴`, `κ = 1`, `lam = 101 / 100`, `cf = 3 / 36864 · 23000`. -/
theorem excess_geometry {p q r s : ℝ} (hs : 0 < s) (hp : 3 / 2 * s ≤ p) (hq : 3 * s ≤ q)
    (hr : 2 * s ≤ r) (hr' : r ≤ 3 * s) :
    40 * ((p * s * r) ^ 4) ^ 2 *
        (1 * (p ^ 8 * q ^ 8) + (101 / 100) ^ 2 * (p ^ 8 * q ^ 8 + r ^ 16)) ≤
      (3 / 36864 * 23000) ^ 2 * (p ^ 8 * q ^ 8 * r ^ 16 * p ^ 8) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have f2 : 256 * s ^ 8 ≤ r ^ 8 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le) hr 8
    have e : (2 * s) ^ 8 = 256 * s ^ 8 := by ring
    rw [e] at h
    exact h
  have f3 : 6561 * (s ^ 8 * r ^ 8) ≤ 256 * (p ^ 8 * q ^ 8) := by
    have hpq : 3 * (s * r) ≤ 2 * (p * q) := by
      have h1 : 3 / 2 * s * (3 * s) ≤ p * q := mul_le_mul hp hq (by linarith) hp0.le
      have h2 : s * r ≤ s * (3 * s) := mul_le_mul_of_nonneg_left hr' hs.le
      linarith [h1, h2]
    have h := pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg hs.le hr0.le)) hpq 8
    have e1 : (3 * (s * r)) ^ 8 = 6561 * (s ^ 8 * r ^ 8) := by ring
    have e2 : (2 * (p * q)) ^ 8 = 256 * (p ^ 8 * q ^ 8) := by ring
    rw [e1, e2] at h
    exact h
  have hX : 0 ≤ p ^ 8 * r ^ 8 := by positivity
  have hPQ : 0 ≤ p ^ 8 * q ^ 8 := by positivity
  have hR8 : 0 ≤ r ^ 8 := by positivity
  have hM : 0 ≤ p ^ 16 * q ^ 8 * r ^ 16 := by positivity
  have g1 : p ^ 8 * r ^ 8 * (256 * s ^ 8 * (p ^ 8 * q ^ 8)) ≤
      p ^ 8 * r ^ 8 * (r ^ 8 * (p ^ 8 * q ^ 8)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f2 hPQ) hX
  have g2 : p ^ 8 * r ^ 8 * (6561 * (s ^ 8 * r ^ 8) * r ^ 8) ≤
      p ^ 8 * r ^ 8 * (256 * (p ^ 8 * q ^ 8) * r ^ 8) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f3 hR8) hX
  have hcf : (7 / 2 : ℝ) ≤ (3 / 36864 * 23000) ^ 2 := by norm_num
  have e101 : ((101 : ℝ) / 100) ^ 2 = 10201 / 10000 := by norm_num
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, c2 = (3 / 36864 * 23000) ^ 2 := ⟨_, rfl⟩
  rw [e101, ← hc2]
  rw [← hc2] at hcf
  have g3 := mul_le_mul_of_nonneg_right hcf hM
  linarith [g1, g2, g3, hM]

end Numbers

/-! ## Section 2. The pairs at two positions of the axis -/

section Lattice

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
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax ax_zero ax_of_ne infNorm_ax normSq_ax)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_nonneg)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (stressFloor stressFloor_pos stress_axis_kernel su2_axis_stress_third)
open Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D
  (su2_cube_pair_law)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (su2_stress_pair_abs su2_stress_pair_cone)
open Aperanton.NegativeThirdCumulantOfASeparatedCubePairWithTheActionOnThePowerWindow4D
  (cubeCubeCov_eq_wCov)
open scoped Real

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "Cb[" w ", " n "]" => plaqCubeCellField χ (atSite w (ax n))
local notation "Tb[" w ", " n "]" => plaqStressTensorField χ 0 0 (atSite w (ax n))

/-- The sum of two sites of the axis. -/
theorem ax_add (m n : ℤ) : ax m + ax n = ax (m + n) := by
  funext μ
  by_cases h : μ = 0
  · subst h
    rw [Pi.add_apply, ax_zero, ax_zero, ax_zero]
  · rw [Pi.add_apply, ax_of_ne m h, ax_of_ne n h, ax_of_ne (m + n) h, add_zero]

/-- The site at the position `j` of the axis is the site at the position `i` displaced by the
    site `j - i` of the axis. -/
theorem atSite_ax_step {M : ℕ} (w : Site4D (cube4 M)) (i j : ℤ) :
    atSite (atSite w (ax i)) (ax (j - i)) = atSite w (ax j) := by
  have e : i + (j - i) = j := by ring
  rw [atSite_add, ax_add, e]

/-- **THE PAIR OF TWO CUBE FIELDS AT TWO POSITIONS OF THE AXIS.** For every `ε > 0` there is
    `T₀` such that on the power window of a parameter `t ≥ T₀`, for two positions `i`, `j` of
    the axis with `t ≤ |j - i| ≤ 8 t - 1`: `(j - i)⁸ β²` times the covariance of the cube
    fields at the two positions is within `ε` of `cubePairConst`. -/
theorem axis_cube_pair {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (w : Site4D (cube4 M)) (i j : ℤ),
        t ≤ (j - i).natAbs → (j - i).natAbs + 1 ≤ 8 * t →
          |(((j - i : ℤ) : ℝ) ^ 2) ^ 4 * (β ^ 2 * wCov χ β (cube4 M) Cb[w, i] Cb[w, j]) -
            cubePairConst| ≤ ε := by
  obtain ⟨T₀, hT₀⟩ := su2_cube_pair_law hε
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb w i j h1 h2
  have hx1 : t ≤ infNormZ4 (ax (j - i)) := by
    rw [infNorm_ax]
    exact h1
  have hx2 : infNormZ4 (ax (j - i)) + 1 ≤ 8 * t := by
    rw [infNorm_ax]
    exact h2
  have h := hT₀ he hm ht hM hb (atSite w (ax i)) hx1 hx2
  rw [atSite_ax_step, normSq_ax, cubeCubeCov_eq_wCov] at h
  exact h

/-- **THE PAIR OF TWO STRESS CUBES AT TWO POSITIONS OF THE AXIS.** There is `T₀` such that on
    the power window of a parameter `t ≥ T₀`, for two positions `i`, `j` of the axis with
    `t ≤ |j - i| ≤ 8 t - 1`: `(j - i)⁸ β²` times the covariance of the stress fields `T₀₀` of
    the cubes at the two positions lies between `5 cubePairConst` and `10 cubePairConst`. -/
theorem axis_stress_pair :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (w : Site4D (cube4 M)) (i j : ℤ),
        t ≤ (j - i).natAbs → (j - i).natAbs + 1 ≤ 8 * t →
          5 * cubePairConst ≤
              (((j - i : ℤ) : ℝ) ^ 2) ^ 4 * (β ^ 2 * wCov χ β (cube4 M) Tb[w, i] Tb[w, j]) ∧
            (((j - i : ℤ) : ℝ) ^ 2) ^ 4 * (β ^ 2 * wCov χ β (cube4 M) Tb[w, i] Tb[w, j]) ≤
              10 * cubePairConst := by
  obtain ⟨T₁, hT₁⟩ := su2_stress_pair_abs
  obtain ⟨T₂, hT₂⟩ := su2_stress_pair_cone
  refine ⟨max T₁ T₂, ?_⟩
  intro M m t _ β he hm ht hM hb w i j h1 h2
  have ht1 : T₁ ≤ t := (le_max_left _ _).trans ht
  have ht2 : T₂ ≤ t := (le_max_right _ _).trans ht
  have hx1 : t ≤ infNormZ4 (ax (j - i)) := by
    rw [infNorm_ax]
    exact h1
  have hx2 : infNormZ4 (ax (j - i)) + 1 ≤ 8 * t := by
    rw [infNorm_ax]
    exact h2
  have ha := hT₁ he hm ht1 hM hb (atSite w (ax i)) hx1 hx2
  have hcone : 15 * normSq (ax (j - i)) ≤ 16 * ((ax (j - i) 0 : ℤ) : ℝ) ^ 2 := by
    rw [normSq_ax, ax_zero]
    linarith [sq_nonneg (((j - i : ℤ) : ℝ))]
  have hc := hT₂ he hm ht2 hM hb (atSite w (ax i)) hx1 hx2 hcone
  rw [atSite_ax_step, normSq_ax] at ha hc
  have e5 : 5 * cubePairConst = 5 / (16 * π ^ 4) := by
    unfold cubePairConst
    ring
  have e10 : 10 * cubePairConst = 10 / (16 * π ^ 4) := by
    unfold cubePairConst
    ring
  rw [e5, e10]
  exact ⟨hc, (abs_le.mp ha).2⟩

/-! ## Section 3. The excess at the scale of the lattice -/

/-- **THE EXCESS OF THE THIRD CUMULANT OF TWO CUBES AND A STRESS CUBE OF SU(2) OVER ITS PAIRS,
    AT THE SCALE OF THE LATTICE.** There is `T₀` such that for `t ≥ T₀`, `T ≥ t`, an even side
    `M = 2 m ≥ 16 T³⁶`, `β ≥ T³⁰⁰` and
    `3 tripleCost 1 6 1 1 ((2 t - 1) t (3 t - 1))⁴ ≤ 4 stressFloor T³`, for every site `w`:
    the covariance of the stress fields at the positions `1 - t`, `t` of the axis is positive,
    and `cubePairConst² / (3 t - 1)¹⁶` plus the product of the two pairs of a cube field with
    its reflection plus the product of the two mixed pairs, times the pair of the stress
    field, is at most the square of the third cumulant of the cube fields at `1 - t`,
    `1 - 2 t` and the stress field at `t`, each covariance times `β²` and the third cumulant
    times `β³`. -/
theorem su2_lattice_excess :
    ∃ T₀ : ℕ, ∀ {M m t T : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t → t ≤ T →
      16 * T ^ 36 ≤ M → (T : ℝ) ^ 300 ≤ β →
      3 * tripleCost 1 6 1 1 * ((2 * (t : ℝ) - 1) * (t : ℝ) * (3 * (t : ℝ) - 1)) ^ 4 ≤
        4 * stressFloor * (T : ℝ) ^ 3 →
      ∀ w : Site4D (cube4 M),
        0 < β ^ 2 * wCov χ β (cube4 M) Tb[w, 1 - (t : ℤ)] Tb[w, (t : ℤ)] ∧
          (1 / (3 * (t : ℝ) - 1) ^ 16 * cubePairConst ^ 2 +
              β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - (t : ℤ)] Cb[w, (t : ℤ)] *
                (β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - 2 * (t : ℤ)] Cb[w, 2 * (t : ℤ)]) +
              β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - (t : ℤ)] Cb[w, 2 * (t : ℤ)] *
                (β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - 2 * (t : ℤ)] Cb[w, (t : ℤ)])) *
              (β ^ 2 * wCov χ β (cube4 M) Tb[w, 1 - (t : ℤ)] Tb[w, (t : ℤ)]) ≤
            (β ^ 3 * wCum3 χ β (cube4 M) Cb[w, 1 - (t : ℤ)] Cb[w, 1 - 2 * (t : ℤ)]
              Tb[w, (t : ℤ)]) ^ 2 := by
  have hα := cubePairConst_pos
  obtain ⟨T₁, hT₁⟩ := axis_cube_pair (ε := cubePairConst / 100)
    (div_pos cubePairConst_pos (by norm_num))
  obtain ⟨T₂, hT₂⟩ := axis_stress_pair
  obtain ⟨R, hR⟩ := stress_axis_kernel
  refine ⟨max (max T₁ T₂) (max R 2), ?_⟩
  intro M m t T _ β he hm ht htT hM hb hwin w
  have ht1 : T₁ ≤ t := ((le_max_left T₁ T₂).trans (le_max_left _ _)).trans ht
  have ht2 : T₂ ≤ t := ((le_max_right T₁ T₂).trans (le_max_left _ _)).trans ht
  have htR : R ≤ t := ((le_max_left R 2).trans (le_max_right _ _)).trans ht
  have ht22 : 2 ≤ t := ((le_max_right R 2).trans (le_max_right _ _)).trans ht
  have hT2 : 2 ≤ T := ht22.trans htT
  have hMt : 16 * t ^ 36 ≤ M :=
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left htT 36)).trans hM
  have htTr : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
  have hbt : (t : ℝ) ^ 300 ≤ β :=
    (pow_le_pow_left₀ (Nat.cast_nonneg t) htTr 300).trans hb
  have hs2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht22
  have hs0 : (0 : ℝ) < (t : ℝ) := by linarith
  -- the three distances
  obtain ⟨p, hpd⟩ : ∃ p : ℝ, p = 2 * (t : ℝ) - 1 := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = 4 * (t : ℝ) - 1 := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = 3 * (t : ℝ) - 1 := ⟨_, rfl⟩
  have hp : 3 / 2 * (t : ℝ) ≤ p := by
    rw [hpd]
    linarith
  have hq : 3 * (t : ℝ) ≤ q := by
    rw [hqd]
    linarith
  have hr : 2 * (t : ℝ) ≤ r := by
    rw [hrd]
    linarith
  have hr' : r ≤ 3 * (t : ℝ) := by
    rw [hrd]
    linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  rw [← hpd, ← hrd] at hwin
  rw [← hrd]
  -- the casts of the differences of the positions
  have cA : ((((t : ℤ) - (1 - (t : ℤ)) : ℤ) : ℝ) ^ 2) ^ 4 = p ^ 8 := by
    rw [hpd]
    push_cast
    ring
  have cB : (((2 * (t : ℤ) - (1 - 2 * (t : ℤ)) : ℤ) : ℝ) ^ 2) ^ 4 = q ^ 8 := by
    rw [hqd]
    push_cast
    ring
  have cC : (((2 * (t : ℤ) - (1 - (t : ℤ)) : ℤ) : ℝ) ^ 2) ^ 4 = r ^ 8 := by
    rw [hrd]
    push_cast
    ring
  have cC' : ((((t : ℤ) - (1 - 2 * (t : ℤ)) : ℤ) : ℝ) ^ 2) ^ 4 = r ^ 8 := by
    rw [hrd]
    push_cast
    ring
  have eD : ((((1 - (t : ℤ)) - (t : ℤ) : ℤ) : ℝ) *
        (((1 - 2 * (t : ℤ)) - (1 - (t : ℤ)) : ℤ) : ℝ) *
        (((t : ℤ) - (1 - 2 * (t : ℤ)) : ℤ) : ℝ)) ^ 4 = (p * (t : ℝ) * r) ^ 4 := by
    rw [hpd, hrd]
    push_cast
    ring
  -- the laws
  have hA := hT₁ he hm ht1 hMt hbt w (1 - (t : ℤ)) (t : ℤ) (by omega) (by omega)
  have hB := hT₁ he hm ht1 hMt hbt w (1 - 2 * (t : ℤ)) (2 * (t : ℤ)) (by omega) (by omega)
  have hC := hT₁ he hm ht1 hMt hbt w (1 - (t : ℤ)) (2 * (t : ℤ)) (by omega) (by omega)
  have hC' := hT₁ he hm ht1 hMt hbt w (1 - 2 * (t : ℤ)) (t : ℤ) (by omega) (by omega)
  have hD := hT₂ he hm ht2 hMt hbt w (1 - (t : ℤ)) (t : ℤ) (by omega) (by omega)
  have hker := hR (t : ℤ) (1 - (t : ℤ)) (1 - 2 * (t : ℤ)) (by omega) (by omega) (by omega)
  have hwin' : 3 * tripleCost 1 6 1 1 *
      ((((1 - (t : ℤ)) - (t : ℤ) : ℤ) : ℝ) *
        (((1 - 2 * (t : ℤ)) - (1 - (t : ℤ)) : ℤ) : ℝ) *
        (((t : ℤ) - (1 - 2 * (t : ℤ)) : ℤ) : ℝ)) ^ 4 ≤ 4 * stressFloor * (T : ℝ) ^ 3 := by
    rw [eD]
    exact hwin
  have hk := su2_axis_stress_third he hm hT2 hM hb w (n₁ := (t : ℤ)) (n₂ := 1 - (t : ℤ))
    (n₃ := 1 - 2 * (t : ℤ)) (by omega) (by omega) (by omega) hker hwin'
  rw [cA] at hA hD
  rw [cB] at hB
  rw [cC] at hC
  rw [cC'] at hC'
  rw [eD] at hk
  -- the six numbers
  obtain ⟨A, hAd⟩ : ∃ A : ℝ,
      A = β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - (t : ℤ)] Cb[w, (t : ℤ)] := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℝ,
      B = β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - 2 * (t : ℤ)] Cb[w, 2 * (t : ℤ)] := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C : ℝ,
      C = β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - (t : ℤ)] Cb[w, 2 * (t : ℤ)] := ⟨_, rfl⟩
  obtain ⟨C', hC'd⟩ : ∃ C' : ℝ,
      C' = β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - 2 * (t : ℤ)] Cb[w, (t : ℤ)] := ⟨_, rfl⟩
  obtain ⟨Dd, hDd⟩ : ∃ Dd : ℝ,
      Dd = β ^ 2 * wCov χ β (cube4 M) Tb[w, 1 - (t : ℤ)] Tb[w, (t : ℤ)] := ⟨_, rfl⟩
  obtain ⟨Kk, hKd⟩ : ∃ Kk : ℝ,
      Kk = β ^ 3 * wCum3 χ β (cube4 M) Cb[w, 1 - (t : ℤ)] Cb[w, 1 - 2 * (t : ℤ)]
        Tb[w, (t : ℤ)] := ⟨_, rfl⟩
  rw [← hAd] at hA
  rw [← hBd] at hB
  rw [← hCd] at hC
  rw [← hC'd] at hC'
  rw [← hDd] at hD
  rw [← hKd] at hk
  rw [← hAd, ← hBd, ← hCd, ← hC'd, ← hDd, ← hKd]
  have hlam0 : (0 : ℝ) ≤ 101 / 100 * cubePairConst := by linarith
  obtain ⟨-, hA2⟩ := abs_le.mp hA
  obtain ⟨hB1, hB2⟩ := abs_le.mp hB
  obtain ⟨hC1, hC2⟩ := abs_le.mp hC
  obtain ⟨hC1', hC2'⟩ := abs_le.mp hC'
  have hp8 : 0 < p ^ 8 := pow_pos hp0 8
  have hq8 : 0 < q ^ 8 := pow_pos hq0 8
  have hr16 : 0 < r ^ 16 := pow_pos hr0 16
  -- the two pairs of a cube field with its reflection
  have hAB : A * B * (p ^ 8 * q ^ 8) ≤ (101 / 100) ^ 2 * cubePairConst ^ 2 := by
    have hA3 : p ^ 8 * A ≤ 101 / 100 * cubePairConst := by linarith
    have hB3 : q ^ 8 * B ≤ 101 / 100 * cubePairConst := by linarith
    have hB0 : 0 ≤ q ^ 8 * B := by linarith
    have h := mul_le_mul hA3 hB3 hB0 hlam0
    have e : A * B * (p ^ 8 * q ^ 8) = p ^ 8 * A * (q ^ 8 * B) := by ring
    have e' : (101 / 100 : ℝ) ^ 2 * cubePairConst ^ 2 =
        101 / 100 * cubePairConst * (101 / 100 * cubePairConst) := by ring
    rw [e, e']
    exact h
  -- the two mixed pairs
  have hCC : C * C' * r ^ 16 ≤ (101 / 100) ^ 2 * cubePairConst ^ 2 := by
    have hc1 : |r ^ 8 * C| ≤ 101 / 100 * cubePairConst := by
      rw [abs_le]
      constructor <;> linarith
    have hc2 : |r ^ 8 * C'| ≤ 101 / 100 * cubePairConst := by
      rw [abs_le]
      constructor <;> linarith
    have h : r ^ 8 * C * (r ^ 8 * C') ≤
        101 / 100 * cubePairConst * (101 / 100 * cubePairConst) :=
      calc r ^ 8 * C * (r ^ 8 * C') ≤ |r ^ 8 * C * (r ^ 8 * C')| := le_abs_self _
        _ = |r ^ 8 * C| * |r ^ 8 * C'| := abs_mul _ _
        _ ≤ 101 / 100 * cubePairConst * (101 / 100 * cubePairConst) :=
            mul_le_mul hc1 hc2 (abs_nonneg _) hlam0
    have e : C * C' * r ^ 16 = r ^ 8 * C * (r ^ 8 * C') := by ring
    have e' : (101 / 100 : ℝ) ^ 2 * cubePairConst ^ 2 =
        101 / 100 * cubePairConst * (101 / 100 * cubePairConst) := by ring
    rw [e, e']
    exact h
  -- the pair of the stress field
  have hDpos : 0 < Dd := by
    by_contra hcon
    have h0 : Dd ≤ 0 := not_lt.mp hcon
    have h1 := mul_nonneg hp8.le (neg_nonneg.mpr h0)
    linarith [hD.1]
  have hDw : Dd * p ^ 8 ≤ 10 * cubePairConst := by linarith [hD.2]
  -- the third cumulant
  have hP : 0 < (p * (t : ℝ) * r) ^ 4 := pow_pos (mul_pos (mul_pos hp0 hs0) hr0) 4
  have hK : stressFloor ≤ 2 * (p * (t : ℝ) * r) ^ 4 * Kk := by
    rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hP)] at hk
    linarith [hk]
  have hκ : 1 / r ^ 16 * r ^ 16 = 1 := one_div_mul_cancel hr16.ne'
  have hG := excess_geometry hs0 hp hq hr hr'
  have main := scaled_excess (mul_pos hp8 hq8) hr16 hp8 hP hα.le (by norm_num : (0 : ℝ) ≤ 1)
    stressFloor_pos.le stressFloor_sq hκ hAB hCC hDpos.le hDw hK hG
  exact ⟨hDpos, main⟩

end Lattice

end

end Aperanton.ExcessOfTheThirdCumulantWithAStressCubeOverThePairsOfSU2AtTheLatticeScale4D
