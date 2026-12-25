/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessOfTheThirdCumulantWithAStressCubeOverThePairsOfSU2AtTheLatticeScale4D
import Aperanton.TubesRoundTheAxisAndTheBoundsOfTheCellPairsAndTriplesOverThem4D

/-!
# The bounds of the six numbers of single cells of SU(2) on the axis, and the comparison under
# carries

Namespace
`Aperanton.BoundsOfTheSixNumbersOfSingleCellsOfSU2OnTheAxisAndTheComparisonUnderCarries4D`.

## What it binds

The pair of two cube fields and the pair of two stress cubes at two positions of the axis
(`axis_cube_pair`, `axis_stress_pair`, root 2518), the kernel of a stress cube and two cubes on
the axis with the third cumulant there (`stress_axis_kernel`, `su2_axis_stress_third`, root
2451), and the bounds of a pair and of a triple at a distance (`pair_bounds`, `triple_bound`,
root 2526).

## What it holds

1. THE COMPARISON OF THE SCALES UNDER CARRIES WITHIN ONE HALF (`carried_comparison`). For
   `s > 0`, `199 s / 100 ≤ p`, `399 s / 100 ≤ q`, `299 s / 100 ≤ r ≤ 3 s`, at `ua = p⁸`,
   `ub = q⁸`, `uc = r⁸`, `w = p⁸`, `P = (p s r)⁴`:

   `40 P² (ua ub + ((1 + 1/2) (101/100))² (ua ub + uc²))
     ≤ ((1 - 1/2) (3 / 36864 · 23000))² ua ub uc² w / (1 + 1/2)`.

2. THE SIX NUMBERS OF SINGLE CELLS ON THE AXIS (`su2_axis_six_bounds`). There is `T₀` such that
   for `t ≥ T₀`, `T ≥ t`, an even side `M = 2 m ≥ 16 T³⁶`, `β ≥ T³⁰⁰` and
   `3 tripleCost 1 6 1 1 ((2 t - 1) t (3 t - 1))⁴ ≤ 4 stressFloor T³`, for every site `w`, with
   `p = 2 t - 1`, `q = 4 t - 1`, `r = 3 t - 1`: `β²` times the covariance of the cube fields at
   the positions `1 - t`, `t` is nonnegative and `p⁸` times it is at most `101/100` of
   `cubePairConst`; the same at `1 - 2 t`, `2 t` with `q⁸`; `r⁸` times `β²` times the
   covariance at `1 - t`, `2 t` and at `1 - 2 t`, `t` is at most `101/100` of `cubePairConst`
   in absolute value; `β²` times the covariance of the stress fields at `1 - t`, `t` is at
   least `5 cubePairConst / p⁸` and `p⁸` times it is at most `10 cubePairConst`;
   `stressFloor ≤ 2 (p t r)⁴ β³ κ₃` for the third cumulant of the cube fields at `1 - t`,
   `1 - 2 t` and the stress field at `t`.

## The constants at the values their hypotheses force

In 1 the left side is at most `40 (3.295225 / 6000 + 2.295225 / 2000) = 0.0679` times
`p¹⁶ q⁸ r¹⁶` (from `6000 s⁸ ≤ r⁸` and `2000 s⁸ r⁸ ≤ p⁸ q⁸`), and the right side is at least
`(7/2) / 6 = 0.5833` times it: the room is `8.6`. The hypotheses of 1 hold for `p = 2 t - 1`,
`q = 4 t - 1`, `r = 3 t - 1`, `s = t` from `t = 100` on. The bounds of 2 are those inside
`su2_lattice_excess` of root 2518, here as statements.

## The controls

At `p = 2 s`, `q = 4 s`, `r = 3 s` the two sides of 1 stand `10.4` apart (desk arithmetic with
`cf² = 3.5034`). There, with the factor `(1 + 1/2)` replaced by `3` and the factor
`(1 - 1/2)²` by `1/100`, the left side is `8.8` times the right side: the carries have to be
within a fixed factor.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field: 2 holds the six numbers of ONE level of the window as statements, and 1
is the comparison that the laws of the cells of the large rungs take when the six numbers are
carried from that level within one half.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.BoundsOfTheSixNumbersOfSingleCellsOfSU2OnTheAxisAndTheComparisonUnderCarries4D

noncomputable section

/-! ## Section 1. The comparison of the scales under carries within one half -/

/-- **THE COMPARISON OF THE SCALES UNDER CARRIES WITHIN ONE HALF**, in the letters of the
    excess over cells: at `ua = p⁸`, `ub = q⁸`, `uc = r⁸`, `w = p⁸`, `P = (p s r)⁴`, for
    `199 s / 100 ≤ p`, `399 s / 100 ≤ q`, `299 s / 100 ≤ r ≤ 3 s`. -/
theorem carried_comparison {p q r s ua ub uc w P : ℝ} (hs : 0 < s)
    (hp : 199 / 100 * s ≤ p) (hq : 399 / 100 * s ≤ q) (hr : 299 / 100 * s ≤ r)
    (hr' : r ≤ 3 * s) (hua : ua = p ^ 8) (hub : ub = q ^ 8) (huc : uc = r ^ 8)
    (hw : w = p ^ 8) (hP : P = (p * s * r) ^ 4) :
    40 * P ^ 2 * (1 * (ua * ub) + ((1 + 1 / 2) * (101 / 100)) ^ 2 * (ua * ub + uc ^ 2)) ≤
      ((1 - 1 / 2) * (3 / 36864 * 23000)) ^ 2 * (ua * ub * uc ^ 2 * (w / (1 + 1 / 2))) := by
  rw [hua, hub, huc, hw, hP]
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have f2 : 6000 * s ^ 8 ≤ r ^ 8 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 299 / 100) hs.le) hr 8
    have e : (299 / 100 * s) ^ 8 = (299 / 100 : ℝ) ^ 8 * s ^ 8 := by ring
    have hn : (6000 : ℝ) ≤ (299 / 100 : ℝ) ^ 8 := by norm_num
    have hs8 : 0 ≤ s ^ 8 := by positivity
    rw [e] at h
    exact (mul_le_mul_of_nonneg_right hn hs8).trans h
  have f3 : 2000 * (s ^ 8 * r ^ 8) ≤ p ^ 8 * q ^ 8 := by
    have hpq : 2646 / 1000 * (s * r) ≤ p * q := by
      have h1 : 199 / 100 * s * (399 / 100 * s) ≤ p * q :=
        mul_le_mul hp hq (by linarith) hp0.le
      have h2 : s * r ≤ s * (3 * s) := mul_le_mul_of_nonneg_left hr' hs.le
      linarith [h1, h2, mul_pos hs hs]
    have h := pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2646 / 1000) (mul_nonneg hs.le hr0.le)) hpq 8
    have e1 : (2646 / 1000 * (s * r)) ^ 8 = (2646 / 1000 : ℝ) ^ 8 * (s ^ 8 * r ^ 8) := by ring
    have e2 : (p * q) ^ 8 = p ^ 8 * q ^ 8 := by ring
    have hn : (2000 : ℝ) ≤ (2646 / 1000 : ℝ) ^ 8 := by norm_num
    have hsr : 0 ≤ s ^ 8 * r ^ 8 := by positivity
    rw [e1, e2] at h
    exact (mul_le_mul_of_nonneg_right hn hsr).trans h
  have hX : 0 ≤ p ^ 8 * r ^ 8 := by positivity
  have hPQ : 0 ≤ p ^ 8 * q ^ 8 := by positivity
  have hR8 : 0 ≤ r ^ 8 := by positivity
  have hM : 0 ≤ p ^ 16 * q ^ 8 * r ^ 16 := by positivity
  have g1 : p ^ 8 * r ^ 8 * (6000 * s ^ 8 * (p ^ 8 * q ^ 8)) ≤
      p ^ 8 * r ^ 8 * (r ^ 8 * (p ^ 8 * q ^ 8)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f2 hPQ) hX
  have g2 : p ^ 8 * r ^ 8 * (2000 * (s ^ 8 * r ^ 8) * r ^ 8) ≤
      p ^ 8 * r ^ 8 * (p ^ 8 * q ^ 8 * r ^ 8) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f3 hR8) hX
  have hcf : (7 / 2 : ℝ) ≤ (3 / 36864 * 23000) ^ 2 := by norm_num
  have e1 : ((1 + 1 / 2 : ℝ) * (101 / 100)) ^ 2 = 91809 / 40000 := by norm_num
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, c2 = (3 / 36864 * 23000) ^ 2 := ⟨_, rfl⟩
  have e2 : ((1 - 1 / 2 : ℝ) * (3 / 36864 * 23000)) ^ 2 = c2 / 4 := by
    rw [hc2]
    ring
  have e3 : p ^ 8 / (1 + 1 / 2) = 2 / 3 * p ^ 8 := by ring
  rw [e1, e2, e3]
  rw [← hc2] at hcf
  have g3 := mul_le_mul_of_nonneg_right hcf hM
  linarith [g1, g2, g3, hM]

/-! ## Section 2. The six numbers of single cells on the axis -/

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
open Aperanton.ExcessOfTheThirdCumulantWithAStressCubeOverThePairsOfSU2AtTheLatticeScale4D
  (cubePairConst cubePairConst_pos axis_cube_pair axis_stress_pair)
open Aperanton.TubesRoundTheAxisAndTheBoundsOfTheCellPairsAndTriplesOverThem4D
  (pair_bounds triple_bound)
open scoped Real

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "Cb[" w ", " n "]" => plaqCubeCellField χ (atSite w (ax n))
local notation "Tb[" w ", " n "]" => plaqStressTensorField χ 0 0 (atSite w (ax n))

/-- **THE SIX NUMBERS OF SINGLE CELLS OF SU(2) ON THE AXIS, WITH THEIR BOUNDS.** There is `T₀`
    such that for `t ≥ T₀`, `T ≥ t`, an even side `M = 2 m ≥ 16 T³⁶`, `β ≥ T³⁰⁰` and
    `3 tripleCost 1 6 1 1 ((2 t - 1) t (3 t - 1))⁴ ≤ 4 stressFloor T³`, for every site `w`:
    the two pairs of a cube field with its reflection are nonnegative with their upper
    bounds, the two mixed pairs are bounded in absolute value, the pair of the stress field
    has its floor and its ceiling, and the third cumulant has its floor. -/
theorem su2_axis_six_bounds :
    ∃ T₀ : ℕ, ∀ {M m t T : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t → t ≤ T →
      16 * T ^ 36 ≤ M → (T : ℝ) ^ 300 ≤ β →
      3 * tripleCost 1 6 1 1 * ((2 * (t : ℝ) - 1) * (t : ℝ) * (3 * (t : ℝ) - 1)) ^ 4 ≤
        4 * stressFloor * (T : ℝ) ^ 3 →
      ∀ w : Site4D (cube4 M),
        (0 ≤ β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - (t : ℤ)] Cb[w, (t : ℤ)] ∧
          ((2 * (t : ℝ) - 1) ^ 2) ^ 4 *
              (β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - (t : ℤ)] Cb[w, (t : ℤ)]) ≤
            101 / 100 * cubePairConst) ∧
        (0 ≤ β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - 2 * (t : ℤ)] Cb[w, 2 * (t : ℤ)] ∧
          ((4 * (t : ℝ) - 1) ^ 2) ^ 4 *
              (β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - 2 * (t : ℤ)] Cb[w, 2 * (t : ℤ)]) ≤
            101 / 100 * cubePairConst) ∧
        |((3 * (t : ℝ) - 1) ^ 2) ^ 4 *
            (β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - (t : ℤ)] Cb[w, 2 * (t : ℤ)])| ≤
          101 / 100 * cubePairConst ∧
        |((3 * (t : ℝ) - 1) ^ 2) ^ 4 *
            (β ^ 2 * wCov χ β (cube4 M) Cb[w, 1 - 2 * (t : ℤ)] Cb[w, (t : ℤ)])| ≤
          101 / 100 * cubePairConst ∧
        (5 * cubePairConst / ((2 * (t : ℝ) - 1) ^ 2) ^ 4 ≤
            β ^ 2 * wCov χ β (cube4 M) Tb[w, 1 - (t : ℤ)] Tb[w, (t : ℤ)] ∧
          ((2 * (t : ℝ) - 1) ^ 2) ^ 4 *
              (β ^ 2 * wCov χ β (cube4 M) Tb[w, 1 - (t : ℤ)] Tb[w, (t : ℤ)]) ≤
            10 * cubePairConst) ∧
        stressFloor ≤
          2 * ((2 * (t : ℝ) - 1) * (t : ℝ) * (3 * (t : ℝ) - 1)) ^ 4 *
            (β ^ 3 * wCum3 χ β (cube4 M) Cb[w, 1 - (t : ℤ)] Cb[w, 1 - 2 * (t : ℤ)]
              Tb[w, (t : ℤ)]) := by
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
  -- the casts of the differences of the positions
  have cA : (((t : ℤ) - (1 - (t : ℤ)) : ℤ) : ℝ) = 2 * (t : ℝ) - 1 := by
    push_cast
    ring
  have cB : ((2 * (t : ℤ) - (1 - 2 * (t : ℤ)) : ℤ) : ℝ) = 4 * (t : ℝ) - 1 := by
    push_cast
    ring
  have cC : ((2 * (t : ℤ) - (1 - (t : ℤ)) : ℤ) : ℝ) = 3 * (t : ℝ) - 1 := by
    push_cast
    ring
  have cC' : (((t : ℤ) - (1 - 2 * (t : ℤ)) : ℤ) : ℝ) = 3 * (t : ℝ) - 1 := by
    push_cast
    ring
  have eD : ((((1 - (t : ℤ)) - (t : ℤ) : ℤ) : ℝ) *
        (((1 - 2 * (t : ℤ)) - (1 - (t : ℤ)) : ℤ) : ℝ) *
        (((t : ℤ) - (1 - 2 * (t : ℤ)) : ℤ) : ℝ)) ^ 4 =
      ((2 * (t : ℝ) - 1) * (t : ℝ) * (3 * (t : ℝ) - 1)) ^ 4 := by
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
  have hp0 : (0 : ℝ) < 2 * (t : ℝ) - 1 := by linarith
  have hq0 : (0 : ℝ) < 4 * (t : ℝ) - 1 := by linarith
  have hr0 : (0 : ℝ) < 3 * (t : ℝ) - 1 := by linarith
  have hP : 0 < ((2 * (t : ℝ) - 1) * (t : ℝ) * (3 * (t : ℝ) - 1)) ^ 4 :=
    pow_pos (mul_pos (mul_pos hp0 (by linarith)) hr0) 4
  have hp8 : 0 < ((2 * (t : ℝ) - 1) ^ 2) ^ 4 := pow_pos (pow_pos hp0 2) 4
  obtain ⟨hC1, hC2⟩ := abs_le.mp hC
  obtain ⟨hC1', hC2'⟩ := abs_le.mp hC'
  refine ⟨pair_bounds hα hp0 le_rfl hA, pair_bounds hα hq0 le_rfl hB, ?_, ?_, ⟨?_, hD.2⟩,
    triple_bound stressFloor_pos hP le_rfl hk⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith
  · rw [div_le_iff₀ hp8]
    linarith [hD.1]

end Lattice

end

end Aperanton.BoundsOfTheSixNumbersOfSingleCellsOfSU2OnTheAxisAndTheComparisonUnderCarries4D
