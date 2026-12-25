/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessOverThePairsForWeightedSumsOverCells4D
import Aperanton.TubesRoundTheAxisAndTheBoundsOfTheCellPairsAndTriplesOverThem4D

/-!
# The excess for weighted sums over three thin tubes of SU(2), at the scale of the lattice

Namespace `Aperanton.ExcessForWeightedSumsOverThreeThinTubesOfSU2AtTheLatticeScale4D`.

## What it binds

The laws of the cells of SU(2) at the scale of the lattice: the pair of two cube fields in
every direction (`su2_cube_pair_law`, root 2354), the pair of two stress cubes with its size
and its sign in the cone (`su2_stress_pair_abs`, `su2_stress_pair_cone`, root 2496), the kernel
of a stress cube and two cubes in the cone with the third cumulant there
(`stress_cone_kernel`, `su2_cone_stress_third`, root 2506); the tubes round the axis with the
bounds over them and the comparison of the distances (`Tube`, `pair_bounds`, `stress_bounds`,
`triple_bound`, `tube_comparison`); the excess over cells (`excess_of_cell_bounds`).

## What it holds

1. THE DIFFERENCE OF TWO SITES OF TWO TUBES (`tube_diff`, `tube_diff_cone`,
   `tube_diff_stress_cone`). For a site `d` of the tube of the radius `2 r` round `n` with
   `|n| = c > 2 r`: `(c - 2 r)² ≤ |d|² ≤ (c + 4 r)²`, `(c - 2 r)² ≤ d₀²`,
   `|d|² ≤ d₀² + 12 r²`, the sup norm lies between `c - 2 r` and `c + 2 r`; `d` lies in the
   cone of the opening `ε` when `2 r ≤ ε (c - 2 r)`, and `15 |d|² ≤ 16 d₀²` when
   `14 r ≤ c - 2 r`.
2. THE LAWS OF THE CELLS OVER TUBES (`tube_cube_pair`, `tube_stress_pair`, `tube_triple`). On
   the power window, for two sites of two tubes of the radius `r` whose positions differ by
   `c` with `t + 2 r ≤ c ≤ 8 t - 2 r - 1`: `β²` times the covariance of the two cube fields is
   nonnegative and `(c - 2 r)⁸` times it is at most `101 / 100` of `cubePairConst`; for the
   two stress cubes (`16 r ≤ c`): nonnegative, `(c - 2 r)⁸` times it at most
   `10 cubePairConst`, `(c + 4 r)⁸` times it at least `5 cubePairConst`. For three sites of
   the tubes of the radius `r` round `1 - t`, `1 - 2 t` (two cubes) and `t` (a stress cube),
   `1000000 r ≤ t`: `stressFloor ≤ 2 Pm β³ κ₃`, `Pm` the fourth power of
   `(2 t - 1 + 4 r) (t + 4 r) (3 t - 1 + 4 r)`.
3. THE EXCESS OVER THREE THIN TUBES (`su2_tube_excess`). There is `T₀` such that for
   `t ≥ T₀`, `T ≥ t`, `1000000 r ≤ t`, an even side `M = 2 m ≥ 16 T³⁶`, `β ≥ T³⁰⁰` and
   `3 tripleCost 1 6 1 1 Pm ≤ 4 stressFloor T³`: for every site `w`, every finite set of
   displacements and nonnegative weights `p₀`, `p₁` supported in the tubes round `1 - t`,
   `1 - 2 t`, `q₀`, `q₁` in the tubes round `t`, `2 t`, `e`, `e'` in the tubes round `t`,
   `1 - t`, with the totals `W₀`, `W₁`, `W₂`: the weighted sum `S_D` of the pairs of the
   stress cubes is nonnegative, positive when `W₂ > 0`, and

   `(cubePairConst² (W₀ W₁)² / (3 t - 1 - 2 r)¹⁶ + S_A S_B + S_C S_C') S_D ≤ S_K²`,

   each covariance times `β²` and each third cumulant times `β³`.

## The constants at the values their hypotheses force

At `r = 0` the distances are those of the module of the excess at the scale of the lattice
(root 2518): `2 t - 1`, `4 t - 1`, `3 t - 1`. With `1000000 r ≤ t` the largest distances of the
triangle exceed the least by at most `6 r`, six millionths of `t`, against the hundredth that
the comparison of the distances allows (its room is `1.41` there), and
`2 r ≤ (t - 2 r) / 200000`, the cone of the opening `1 / 200000` of root 2506.

## The controls

With one site of weight one in each tube (`r = 0`) the statement 3 is `su2_lattice_excess` of
root 2518, with the same constant `cubePairConst² / (3 t - 1)¹⁶`. With `W₂ = 0` both sides of
3 are zero. The weights of 3 are any nonnegative numbers: the bounds are asked of the laws
only at the sites of nonzero weight, which the six tubes place in the windows and the cones.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`exists_fourPointClause_of_stress_excess`, root 2451;
`StressExcessAtLargeRungs`, root 2489): 3 is that inequality for the weighted sums of cube
fields and stress cubes over thin tubes, the form the three rung numbers take (the module of
the rung numbers as sums over the cells), for Wilson's weight at a fixed number of lattice
steps and with no hypothesis. The proof of 3 reads the laws of the cells only through 2: the
excess over cells and the comparison of the distances hold no field.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.ExcessForWeightedSumsOverThreeThinTubesOfSU2AtTheLatticeScale4D

noncomputable section

/-! ## Section 1. The difference of two sites of two tubes -/

section Geometry

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.KernelOfAStressCubeAndTwoCubesInAConeRoundTheAxis4D (InCone)
open Aperanton.TubesRoundTheAxisAndTheBoundsOfTheCellPairsAndTriplesOverThem4D (Tube)

/-- **The sizes of a site of a tube of the radius `2 r` round `n`, `|n| = c > 2 r`.** -/
theorem tube_diff {r c : ℕ} {n : ℤ} {d : SiteZ4} (h : Tube (2 * (r : ℤ)) n d)
    (hc : |n| = (c : ℤ)) (hrc : 2 * r < c) :
    ((c : ℝ) - 2 * (r : ℝ)) ^ 2 ≤ normSq d ∧ normSq d ≤ ((c : ℝ) + 4 * (r : ℝ)) ^ 2 ∧
      ((c : ℝ) - 2 * (r : ℝ)) ^ 2 ≤ (d 0 : ℝ) ^ 2 ∧
      normSq d ≤ (d 0 : ℝ) ^ 2 + 3 * (2 * (r : ℝ)) ^ 2 ∧
      c - 2 * r ≤ infNormZ4 d ∧ infNormZ4 d ≤ c + 2 * r := by
  have hR : (0 : ℤ) ≤ 2 * (r : ℤ) := by omega
  have hn : 2 * (r : ℤ) < |n| := by
    rw [hc]
    omega
  obtain ⟨g1, g2⟩ := h.sq_le_normSq hR hn
  obtain ⟨g3, g4⟩ := h.normSq_le hR hn
  obtain ⟨-, -, -, f4, f5⟩ := h.facts hR hn
  rw [hc] at g1 g2 g4 f4 f5
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] at g1 g2 g3 g4
  have e : (c : ℝ) + 2 * (2 * (r : ℝ)) = (c : ℝ) + 4 * (r : ℝ) := by ring
  rw [e] at g4
  exact ⟨g2, g4, g1, g3, by omega, by omega⟩

/-- Such a site lies in the cone of the opening `ε` when `2 r ≤ ε (c - 2 r)`. -/
theorem tube_diff_cone {r c : ℕ} {n : ℤ} {d : SiteZ4} (h : Tube (2 * (r : ℤ)) n d)
    (hc : |n| = (c : ℤ)) (hrc : 2 * r < c) {ε : ℝ} (hε : 0 ≤ ε)
    (hcone : 2 * (r : ℝ) ≤ ε * ((c : ℝ) - 2 * (r : ℝ))) : InCone ε d := by
  have hR : (0 : ℤ) ≤ 2 * (r : ℤ) := by omega
  have hn : 2 * (r : ℤ) < |n| := by
    rw [hc]
    omega
  refine h.inCone hR hn hε ?_
  rw [hc]
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
  exact hcone

/-- Such a site has `15 |d|² ≤ 16 d₀²` when `14 r ≤ c - 2 r`. -/
theorem tube_diff_stress_cone {r c : ℕ} {n : ℤ} {d : SiteZ4} (h : Tube (2 * (r : ℤ)) n d)
    (hc : |n| = (c : ℤ)) (hrc : 2 * r < c)
    (h7 : 7 * (2 * (r : ℝ)) ≤ (c : ℝ) - 2 * (r : ℝ)) :
    15 * normSq d ≤ 16 * (d 0 : ℝ) ^ 2 := by
  have hR : (0 : ℤ) ≤ 2 * (r : ℤ) := by omega
  have hn : 2 * (r : ℤ) < |n| := by
    rw [hc]
    omega
  refine h.stress_cone hR hn ?_
  rw [hc]
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
  exact h7

end Geometry

/-! ## Section 2. The laws of the cells over tubes -/

section Laws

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
  (stressFloor stressFloor_pos)
open Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D
  (su2_cube_pair_law)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (su2_stress_pair_abs su2_stress_pair_cone)
open Aperanton.NegativeThirdCumulantOfASeparatedCubePairWithTheActionOnThePowerWindow4D
  (cubeCubeCov_eq_wCov)
open Aperanton.KernelOfAStressCubeAndTwoCubesInAConeRoundTheAxis4D
  (InCone coneOpening stress_cone_kernel su2_cone_stress_third)
open Aperanton.ExcessOfTheThirdCumulantWithAStressCubeOverThePairsOfSU2AtTheLatticeScale4D
  (cubePairConst cubePairConst_pos stressFloor_sq)
open Aperanton.ExcessOverThePairsForWeightedSumsOverCells4D
  (excess_of_cell_bounds wsum2_ge wsum2_const_mul)
open Aperanton.TubesRoundTheAxisAndTheBoundsOfTheCellPairsAndTriplesOverThem4D
  (Tube pair_bounds stress_bounds triple_bound tube_comparison)
open scoped Real

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "Cs[" w ", " x "]" => plaqCubeCellField χ (atSite w x)
local notation "Ts[" w ", " x "]" => plaqStressTensorField χ 0 0 (atSite w x)

/-- **THE PAIR OF TWO CUBE FIELDS OVER TWO TUBES.** On the power window of a parameter `t`,
    for two sites of two tubes of the radius `r` whose positions differ by `c` with
    `t + 2 r ≤ c` and `c + 2 r + 1 ≤ 8 t`: `β²` times the covariance of the two cube fields is
    nonnegative, and `(c - 2 r)⁸` times it is at most `101 / 100` of `cubePairConst`. -/
theorem tube_cube_pair :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (w : Site4D (cube4 M)) {r c : ℕ}
        {n₁ n₂ : ℤ} {σ τ : SiteZ4}, Tube (r : ℤ) n₁ σ → Tube (r : ℤ) n₂ τ →
        |n₂ - n₁| = (c : ℤ) → t + 2 * r ≤ c → c + 2 * r + 1 ≤ 8 * t →
          0 ≤ β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ] ∧
            (((c : ℝ) - 2 * (r : ℝ)) ^ 2) ^ 4 *
                (β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ]) ≤
              101 / 100 * cubePairConst := by
  obtain ⟨T₀, hT₀⟩ := su2_cube_pair_law (ε := cubePairConst / 100)
    (div_pos cubePairConst_pos (by norm_num))
  refine ⟨max T₀ 1, ?_⟩
  intro M m t _ β he hm ht hM hb w r c n₁ n₂ σ τ hσ hτ hc h1 h2
  have ht0 : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have hrc : 2 * r < c := by omega
  have hd := hσ.sub hτ
  obtain ⟨g1, -, -, -, f4, f5⟩ := tube_diff hd hc hrc
  have hlaw := hT₀ he hm ht0 hM hb (atSite w σ) (x := τ - σ) (by omega) (by omega)
  have e : σ + (τ - σ) = τ := by abel
  rw [atSite_add, e, cubeCubeCov_eq_wCov] at hlaw
  have hL : (0 : ℝ) < (c : ℝ) - 2 * (r : ℝ) := by
    have h3 : ((2 * r : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast hrc
    push_cast at h3
    linarith
  exact pair_bounds cubePairConst_pos hL g1 hlaw

/-- **THE PAIR OF TWO STRESS CUBES OVER TWO TUBES.** On the power window of a parameter `t`,
    for two sites of two tubes of the radius `r` whose positions differ by `c` with
    `t + 2 r ≤ c`, `c + 2 r + 1 ≤ 8 t` and `16 r ≤ c`: `β²` times the covariance of the two
    stress fields `T₀₀` is nonnegative, `(c - 2 r)⁸` times it is at most `10 cubePairConst`
    and `(c + 4 r)⁸` times it is at least `5 cubePairConst`. -/
theorem tube_stress_pair :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (w : Site4D (cube4 M)) {r c : ℕ}
        {n₁ n₂ : ℤ} {σ τ : SiteZ4}, Tube (r : ℤ) n₁ σ → Tube (r : ℤ) n₂ τ →
        |n₂ - n₁| = (c : ℤ) → t + 2 * r ≤ c → c + 2 * r + 1 ≤ 8 * t → 16 * r ≤ c →
          0 ≤ β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ] ∧
            (((c : ℝ) - 2 * (r : ℝ)) ^ 2) ^ 4 *
                (β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ]) ≤ 10 * cubePairConst ∧
            5 * cubePairConst ≤ (((c : ℝ) + 4 * (r : ℝ)) ^ 2) ^ 4 *
              (β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ]) := by
  obtain ⟨T₁, hT₁⟩ := su2_stress_pair_abs
  obtain ⟨T₂, hT₂⟩ := su2_stress_pair_cone
  refine ⟨max (max T₁ T₂) 1, ?_⟩
  intro M m t _ β he hm ht hM hb w r c n₁ n₂ σ τ hσ hτ hc h1 h2 h16
  have ht1 : T₁ ≤ t := ((le_max_left T₁ T₂).trans (le_max_left _ _)).trans ht
  have ht2 : T₂ ≤ t := ((le_max_right T₁ T₂).trans (le_max_left _ _)).trans ht
  have ht3 : 1 ≤ t := (le_max_right _ _).trans ht
  have hrc : 2 * r < c := by omega
  have hd := hσ.sub hτ
  obtain ⟨g1, g2, -, -, f4, f5⟩ := tube_diff hd hc hrc
  have h7 : 7 * (2 * (r : ℝ)) ≤ (c : ℝ) - 2 * (r : ℝ) := by
    have h3 : ((16 * r : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h16
    push_cast at h3
    linarith
  have hcone := tube_diff_stress_cone hd hc hrc h7
  have ha := hT₁ he hm ht1 hM hb (atSite w σ) (x := τ - σ) (by omega) (by omega)
  have hcn := hT₂ he hm ht2 hM hb (atSite w σ) (x := τ - σ) (by omega) (by omega) hcone
  have e : σ + (τ - σ) = τ := by abel
  rw [atSite_add, e] at ha hcn
  have hL : (0 : ℝ) < (c : ℝ) - 2 * (r : ℝ) := by
    have h3 : ((2 * r : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast hrc
    push_cast at h3
    linarith
  have e5 : 5 * cubePairConst = 5 / (16 * π ^ 4) := by
    unfold cubePairConst
    ring
  have e10 : 10 * cubePairConst = 10 / (16 * π ^ 4) := by
    unfold cubePairConst
    ring
  rw [← e5] at hcn
  rw [← e10] at ha
  exact stress_bounds cubePairConst_pos hL g1 g2 hcn (abs_le.mp ha).2

/-- **THE THIRD CUMULANT OF TWO CUBE FIELDS AND A STRESS CUBE OVER THREE THIN TUBES.** There is
    `T₀` such that for `t ≥ T₀`, `T ≥ t`, `1000000 r ≤ t`, an even side `M = 2 m ≥ 16 T³⁶`,
    `β ≥ T³⁰⁰` and `3 tripleCost 1 6 1 1 Pm ≤ 4 stressFloor T³`, `Pm` the fourth power of
    `(2 t - 1 + 4 r) (t + 4 r) (3 t - 1 + 4 r)`: for sites `σ`, `τ`, `ρ` of the tubes of the
    radius `r` round `1 - t`, `1 - 2 t`, `t`: `stressFloor ≤ 2 Pm β³ κ₃` for the third
    cumulant of the cube fields at `σ`, `τ` and the stress field at `ρ`. -/
theorem tube_triple :
    ∃ T₀ : ℕ, ∀ {M m t T r : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t → t ≤ T →
      1000000 * r ≤ t → 16 * T ^ 36 ≤ M → (T : ℝ) ^ 300 ≤ β →
      3 * tripleCost 1 6 1 1 *
          ((2 * (t : ℝ) - 1 + 4 * (r : ℝ)) * ((t : ℝ) + 4 * (r : ℝ)) *
            (3 * (t : ℝ) - 1 + 4 * (r : ℝ))) ^ 4 ≤ 4 * stressFloor * (T : ℝ) ^ 3 →
      ∀ (w : Site4D (cube4 M)) {σ τ ρ : SiteZ4}, Tube (r : ℤ) (1 - (t : ℤ)) σ →
        Tube (r : ℤ) (1 - 2 * (t : ℤ)) τ → Tube (r : ℤ) (t : ℤ) ρ →
          stressFloor ≤
            2 * ((2 * (t : ℝ) - 1 + 4 * (r : ℝ)) * ((t : ℝ) + 4 * (r : ℝ)) *
                (3 * (t : ℝ) - 1 + 4 * (r : ℝ))) ^ 4 *
              (β ^ 3 * wCum3 χ β (cube4 M) Cs[w, σ] Cs[w, τ] Ts[w, ρ]) := by
  obtain ⟨R₀, hR₀⟩ := stress_cone_kernel
  refine ⟨max (2 * R₀) 2, ?_⟩
  intro M m t T r _ β he hm ht htT hr hM hb hwin w σ τ ρ hσ hτ hρ
  have hR₀t : 2 * R₀ ≤ t := (le_max_left _ _).trans ht
  have ht2 : 2 ≤ t := (le_max_right _ _).trans ht
  have hT2 : 2 ≤ T := ht2.trans htT
  -- the three distances as natural numbers
  obtain ⟨ca, hca⟩ : ∃ c : ℕ, c + 1 = 2 * t := ⟨2 * t - 1, by omega⟩
  obtain ⟨cc, hcc⟩ : ∃ c : ℕ, c + 1 = 3 * t := ⟨3 * t - 1, by omega⟩
  have hcar : (ca : ℝ) = 2 * (t : ℝ) - 1 := by
    have h3 : ((ca + 1 : ℕ) : ℝ) = ((2 * t : ℕ) : ℝ) := by exact_mod_cast hca
    push_cast at h3
    linarith
  have hccr : (cc : ℝ) = 3 * (t : ℝ) - 1 := by
    have h3 : ((cc + 1 : ℕ) : ℝ) = ((3 * t : ℕ) : ℝ) := by exact_mod_cast hcc
    push_cast at h3
    linarith
  have hrr : 1000000 * (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have htr : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  -- the three differences
  have d21 := hρ.sub hσ
  have d32 := hσ.sub hτ
  have d13 := hτ.sub hρ
  have c21 : |(1 - (t : ℤ)) - (t : ℤ)| = (ca : ℤ) := by
    rw [abs_of_nonpos (by omega : (1 - (t : ℤ)) - (t : ℤ) ≤ 0)]
    omega
  have c32 : |(1 - 2 * (t : ℤ)) - (1 - (t : ℤ))| = (t : ℤ) := by
    rw [abs_of_nonpos (by omega : (1 - 2 * (t : ℤ)) - (1 - (t : ℤ)) ≤ 0)]
    omega
  have c13 : |(t : ℤ) - (1 - 2 * (t : ℤ))| = (cc : ℤ) := by
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (t : ℤ) - (1 - 2 * (t : ℤ)))]
    omega
  have k21 : 2 * r < ca := by omega
  have k32 : 2 * r < t := by omega
  have k13 : 2 * r < cc := by omega
  obtain ⟨a1, a2, -, -, a5, -⟩ := tube_diff d21 c21 k21
  obtain ⟨b1, b2, -, -, b5, -⟩ := tube_diff d32 c32 k32
  obtain ⟨e1, e2, -, -, e5, -⟩ := tube_diff d13 c13 k13
  have hε : (0 : ℝ) ≤ coneOpening := by
    unfold coneOpening
    norm_num
  have cone21 : InCone coneOpening (σ - ρ) := tube_diff_cone d21 c21 k21 hε (by
    unfold coneOpening
    rw [hcar]
    linarith)
  have cone32 : InCone coneOpening (τ - σ) := tube_diff_cone d32 c32 k32 hε (by
    unfold coneOpening
    linarith)
  have cone13 : InCone coneOpening (ρ - τ) := tube_diff_cone d13 c13 k13 hε (by
    unfold coneOpening
    rw [hccr]
    linarith)
  have hk := hR₀ ρ σ τ cone21 cone32 cone13 (by omega) (by omega) (by omega)
  -- the sizes of the three sites
  have hrz : (0 : ℤ) ≤ (r : ℤ) := by omega
  have nρ := (hρ.facts hrz (lt_abs.mpr (Or.inl (by omega)))).2.2.2.2
  have nσ := (hσ.facts hrz (lt_abs.mpr (Or.inr (by omega)))).2.2.2.2
  have nτ := (hτ.facts hrz (lt_abs.mpr (Or.inr (by omega)))).2.2.2.2
  have aρ : |(t : ℤ)| ≤ (t : ℤ) := (abs_of_nonneg (by omega : (0 : ℤ) ≤ (t : ℤ))).le
  have aσ : |1 - (t : ℤ)| ≤ (t : ℤ) := by
    rw [abs_of_nonpos (by omega : 1 - (t : ℤ) ≤ 0)]
    omega
  have aτ : |1 - 2 * (t : ℤ)| ≤ 2 * (t : ℤ) := by
    rw [abs_of_nonpos (by omega : 1 - 2 * (t : ℤ) ≤ 0)]
    omega
  -- the product of the three squared distances
  obtain ⟨Q1, hQ1⟩ : ∃ Q : ℝ, Q = normSq (σ - ρ) := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q : ℝ, Q = normSq (τ - σ) := ⟨_, rfl⟩
  obtain ⟨Q3, hQ3⟩ : ∃ Q : ℝ, Q = normSq (ρ - τ) := ⟨_, rfl⟩
  rw [← hQ1] at a1 a2
  rw [← hQ2] at b1 b2
  rw [← hQ3] at e1 e2
  rw [hcar] at a1 a2
  rw [hccr] at e1 e2
  have la : (0 : ℝ) < 2 * (t : ℝ) - 1 - 2 * (r : ℝ) := by linarith
  have lb : (0 : ℝ) < (t : ℝ) - 2 * (r : ℝ) := by linarith
  have lc : (0 : ℝ) < 3 * (t : ℝ) - 1 - 2 * (r : ℝ) := by linarith
  have hQ1p : 0 < Q1 := lt_of_lt_of_le (pow_pos la 2) a1
  have hQ2p : 0 < Q2 := lt_of_lt_of_le (pow_pos lb 2) b1
  have hQ3p : 0 < Q3 := lt_of_lt_of_le (pow_pos lc 2) e1
  have hPx : 0 < (Q1 * Q2 * Q3) ^ 2 := pow_pos (mul_pos (mul_pos hQ1p hQ2p) hQ3p) 2
  have hle : (Q1 * Q2 * Q3) ^ 2 ≤
      ((2 * (t : ℝ) - 1 + 4 * (r : ℝ)) * ((t : ℝ) + 4 * (r : ℝ)) *
        (3 * (t : ℝ) - 1 + 4 * (r : ℝ))) ^ 4 := by
    have m1 : Q1 * Q2 ≤ (2 * (t : ℝ) - 1 + 4 * (r : ℝ)) ^ 2 * ((t : ℝ) + 4 * (r : ℝ)) ^ 2 :=
      mul_le_mul a2 b2 hQ2p.le (sq_nonneg _)
    have m2 : Q1 * Q2 * Q3 ≤ (2 * (t : ℝ) - 1 + 4 * (r : ℝ)) ^ 2 *
        ((t : ℝ) + 4 * (r : ℝ)) ^ 2 * (3 * (t : ℝ) - 1 + 4 * (r : ℝ)) ^ 2 :=
      mul_le_mul m1 e2 hQ3p.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have m3 := pow_le_pow_left₀ (mul_pos (mul_pos hQ1p hQ2p) hQ3p).le m2 2
    have e4 : ((2 * (t : ℝ) - 1 + 4 * (r : ℝ)) ^ 2 * ((t : ℝ) + 4 * (r : ℝ)) ^ 2 *
        (3 * (t : ℝ) - 1 + 4 * (r : ℝ)) ^ 2) ^ 2 =
        ((2 * (t : ℝ) - 1 + 4 * (r : ℝ)) * ((t : ℝ) + 4 * (r : ℝ)) *
          (3 * (t : ℝ) - 1 + 4 * (r : ℝ))) ^ 4 := by ring
    rw [e4] at m3
    exact m3
  have htc : 0 ≤ tripleCost 1 6 1 1 := by
    unfold tripleCost
    positivity
  have hwin' : 3 * tripleCost 1 6 1 1 * (Q1 * Q2 * Q3) ^ 2 ≤
      4 * stressFloor * (T : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) htc)).trans hwin
  rw [← hQ1, ← hQ2, ← hQ3] at hk
  have hk3 := su2_cone_stress_third he hm hT2 hM hb w (x₁ := ρ) (x₂ := σ) (x₃ := τ)
    (by omega) (by omega) (by omega) (by rw [← hQ1, ← hQ2, ← hQ3]; exact hk)
    (by rw [← hQ1, ← hQ2, ← hQ3]; exact hwin')
  rw [← hQ1, ← hQ2, ← hQ3] at hk3
  exact triple_bound stressFloor_pos hPx hle hk3

/-! ## Section 3. The excess over three thin tubes -/

/-- **THE EXCESS FOR WEIGHTED SUMS OVER THREE THIN TUBES OF SU(2), AT THE SCALE OF THE
    LATTICE.** There is `T₀` such that for `t ≥ T₀`, `T ≥ t`, `1000000 r ≤ t`, an even side
    `M = 2 m ≥ 16 T³⁶`, `β ≥ T³⁰⁰` and `3 tripleCost 1 6 1 1 Pm ≤ 4 stressFloor T³`: for
    nonnegative weights supported in the six tubes, with the totals `W₀`, `W₁`, `W₂`, the
    weighted sum of the pairs of the stress cubes is nonnegative, positive when `W₂ > 0`, and
    the weighted sums of the pairs and of the triples satisfy the excess. -/
theorem su2_tube_excess :
    ∃ T₀ : ℕ, ∀ {M m t T r : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t → t ≤ T →
      1000000 * r ≤ t → 16 * T ^ 36 ≤ M → (T : ℝ) ^ 300 ≤ β →
      3 * tripleCost 1 6 1 1 *
          ((2 * (t : ℝ) - 1 + 4 * (r : ℝ)) * ((t : ℝ) + 4 * (r : ℝ)) *
            (3 * (t : ℝ) - 1 + 4 * (r : ℝ))) ^ 4 ≤ 4 * stressFloor * (T : ℝ) ^ 3 →
      ∀ (w : Site4D (cube4 M)) (s : Finset SiteZ4) (p₀ p₁ q₀ q₁ e e' : SiteZ4 → ℝ)
        {W₀ W₁ W₂ : ℝ},
        (∀ x ∈ s, 0 ≤ p₀ x) → (∀ x ∈ s, 0 ≤ p₁ x) → (∀ x ∈ s, 0 ≤ q₀ x) →
        (∀ x ∈ s, 0 ≤ q₁ x) → (∀ x ∈ s, 0 ≤ e x) → (∀ x ∈ s, 0 ≤ e' x) →
        ∑ x ∈ s, p₀ x = W₀ → ∑ x ∈ s, q₀ x = W₀ → ∑ x ∈ s, p₁ x = W₁ →
        ∑ x ∈ s, q₁ x = W₁ → ∑ x ∈ s, e x = W₂ → ∑ x ∈ s, e' x = W₂ →
        (∀ x ∈ s, p₀ x ≠ 0 → Tube (r : ℤ) (1 - (t : ℤ)) x) →
        (∀ x ∈ s, p₁ x ≠ 0 → Tube (r : ℤ) (1 - 2 * (t : ℤ)) x) →
        (∀ x ∈ s, q₀ x ≠ 0 → Tube (r : ℤ) (t : ℤ) x) →
        (∀ x ∈ s, q₁ x ≠ 0 → Tube (r : ℤ) (2 * (t : ℤ)) x) →
        (∀ x ∈ s, e x ≠ 0 → Tube (r : ℤ) (t : ℤ) x) →
        (∀ x ∈ s, e' x ≠ 0 → Tube (r : ℤ) (1 - (t : ℤ)) x) →
          (0 ≤ ∑ σ ∈ s, e' σ * ∑ τ ∈ s, e τ *
              (β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ]) ∧
            (1 / ((((3 * (t : ℝ) - 1 - 2 * (r : ℝ)) ^ 2) ^ 4) ^ 2) * cubePairConst ^ 2 *
                  (W₀ * W₁) ^ 2 +
                (∑ σ ∈ s, p₀ σ * ∑ τ ∈ s, q₀ τ *
                    (β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ])) *
                  (∑ σ ∈ s, p₁ σ * ∑ τ ∈ s, q₁ τ *
                    (β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ])) +
                (∑ σ ∈ s, p₀ σ * ∑ τ ∈ s, q₁ τ *
                    (β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ])) *
                  (∑ σ ∈ s, p₁ σ * ∑ τ ∈ s, q₀ τ *
                    (β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ]))) *
                (∑ σ ∈ s, e' σ * ∑ τ ∈ s, e τ *
                  (β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ])) ≤
              (∑ ρ ∈ s, e ρ * ∑ τ ∈ s, p₁ τ * ∑ σ ∈ s, p₀ σ *
                (β ^ 3 * wCum3 χ β (cube4 M) Cs[w, σ] Cs[w, τ] Ts[w, ρ])) ^ 2) ∧
            (0 < W₂ → 0 < ∑ σ ∈ s, e' σ * ∑ τ ∈ s, e τ *
              (β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ])) := by
  obtain ⟨T₁, hT₁⟩ := tube_cube_pair
  obtain ⟨T₂, hT₂⟩ := tube_stress_pair
  obtain ⟨T₃, hT₃⟩ := tube_triple
  refine ⟨max (max T₁ T₂) (max T₃ 4), ?_⟩
  intro M m t T r _ β he hm ht htT hr hM hb hwin w s p₀ p₁ q₀ q₁ e e' W₀ W₁ W₂
    hp₀ hp₁ hq₀ hq₁ he0 he'0 sp₀ sq₀ sp₁ sq₁ se se' tp₀ tp₁ tq₀ tq₁ te te'
  have ht1 : T₁ ≤ t := ((le_max_left T₁ T₂).trans (le_max_left _ _)).trans ht
  have ht2 : T₂ ≤ t := ((le_max_right T₁ T₂).trans (le_max_left _ _)).trans ht
  have ht3 : T₃ ≤ t := ((le_max_left T₃ 4).trans (le_max_right _ _)).trans ht
  have ht4 : 4 ≤ t := ((le_max_right T₃ 4).trans (le_max_right _ _)).trans ht
  have hMt : 16 * t ^ 36 ≤ M :=
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left htT 36)).trans hM
  have htTr : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
  have hbt : (t : ℝ) ^ 300 ≤ β :=
    (pow_le_pow_left₀ (Nat.cast_nonneg t) htTr 300).trans hb
  have hα := cubePairConst_pos
  -- the three distances as natural numbers
  obtain ⟨ca, hca⟩ : ∃ c : ℕ, c + 1 = 2 * t := ⟨2 * t - 1, by omega⟩
  obtain ⟨cb, hcb⟩ : ∃ c : ℕ, c + 1 = 4 * t := ⟨4 * t - 1, by omega⟩
  obtain ⟨cc, hcc⟩ : ∃ c : ℕ, c + 1 = 3 * t := ⟨3 * t - 1, by omega⟩
  have hcar : (ca : ℝ) = 2 * (t : ℝ) - 1 := by
    have h3 : ((ca + 1 : ℕ) : ℝ) = ((2 * t : ℕ) : ℝ) := by exact_mod_cast hca
    push_cast at h3
    linarith
  have hcbr : (cb : ℝ) = 4 * (t : ℝ) - 1 := by
    have h3 : ((cb + 1 : ℕ) : ℝ) = ((4 * t : ℕ) : ℝ) := by exact_mod_cast hcb
    push_cast at h3
    linarith
  have hccr : (cc : ℝ) = 3 * (t : ℝ) - 1 := by
    have h3 : ((cc + 1 : ℕ) : ℝ) = ((3 * t : ℕ) : ℝ) := by exact_mod_cast hcc
    push_cast at h3
    linarith
  have hrr : 1000000 * (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have htr : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  -- the four absolute values
  have dA : |(t : ℤ) - (1 - (t : ℤ))| = (ca : ℤ) := by
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (t : ℤ) - (1 - (t : ℤ)))]
    omega
  have dB : |2 * (t : ℤ) - (1 - 2 * (t : ℤ))| = (cb : ℤ) := by
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * (t : ℤ) - (1 - 2 * (t : ℤ)))]
    omega
  have dC : |2 * (t : ℤ) - (1 - (t : ℤ))| = (cc : ℤ) := by
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * (t : ℤ) - (1 - (t : ℤ)))]
    omega
  have dC' : |(t : ℤ) - (1 - 2 * (t : ℤ))| = (cc : ℤ) := by
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (t : ℤ) - (1 - 2 * (t : ℤ)))]
    omega
  -- the least distances and the largest distances of the triangle
  obtain ⟨la, hla⟩ : ∃ x : ℝ, x = (ca : ℝ) - 2 * (r : ℝ) := ⟨_, rfl⟩
  obtain ⟨lb, hlb⟩ : ∃ x : ℝ, x = (cb : ℝ) - 2 * (r : ℝ) := ⟨_, rfl⟩
  obtain ⟨lc, hlc⟩ : ∃ x : ℝ, x = (cc : ℝ) - 2 * (r : ℝ) := ⟨_, rfl⟩
  have hla0 : 0 < la := by
    rw [hla, hcar]
    linarith
  have hlb0 : 0 < lb := by
    rw [hlb, hcbr]
    linarith
  have hlc0 : 0 < lc := by
    rw [hlc, hccr]
    linarith
  -- the laws at the sites of nonzero weight
  have hA : ∀ σ ∈ s, ∀ τ ∈ s, p₀ σ ≠ 0 → q₀ τ ≠ 0 →
      0 ≤ β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ] ∧
        (la ^ 2) ^ 4 * (β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ]) ≤
          101 / 100 * cubePairConst := fun σ hσ τ hτ h1 h2 ↦ by
    rw [hla]
    exact hT₁ he hm ht1 hMt hbt w (tp₀ σ hσ h1) (tq₀ τ hτ h2) dA (by omega) (by omega)
  have hB : ∀ σ ∈ s, ∀ τ ∈ s, p₁ σ ≠ 0 → q₁ τ ≠ 0 →
      0 ≤ β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ] ∧
        (lb ^ 2) ^ 4 * (β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ]) ≤
          101 / 100 * cubePairConst := fun σ hσ τ hτ h1 h2 ↦ by
    rw [hlb]
    exact hT₁ he hm ht1 hMt hbt w (tp₁ σ hσ h1) (tq₁ τ hτ h2) dB (by omega) (by omega)
  have hC : ∀ σ ∈ s, ∀ τ ∈ s, p₀ σ ≠ 0 → q₁ τ ≠ 0 →
      |(lc ^ 2) ^ 4 * (β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ])| ≤
        101 / 100 * cubePairConst := fun σ hσ τ hτ h1 h2 ↦ by
    rw [hlc]
    obtain ⟨k1, k2⟩ :=
      hT₁ he hm ht1 hMt hbt w (tp₀ σ hσ h1) (tq₁ τ hτ h2) dC (by omega) (by omega)
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) 4) k1)]
    exact k2
  have hC' : ∀ σ ∈ s, ∀ τ ∈ s, p₁ σ ≠ 0 → q₀ τ ≠ 0 →
      |(lc ^ 2) ^ 4 * (β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ])| ≤
        101 / 100 * cubePairConst := fun σ hσ τ hτ h1 h2 ↦ by
    rw [hlc]
    obtain ⟨k1, k2⟩ :=
      hT₁ he hm ht1 hMt hbt w (tp₁ σ hσ h1) (tq₀ τ hτ h2) dC' (by omega) (by omega)
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) 4) k1)]
    exact k2
  have hDall : ∀ σ ∈ s, ∀ τ ∈ s, e' σ ≠ 0 → e τ ≠ 0 →
      0 ≤ β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ] ∧
        (la ^ 2) ^ 4 * (β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ]) ≤
          10 * cubePairConst ∧
        5 * cubePairConst ≤ (((ca : ℝ) + 4 * (r : ℝ)) ^ 2) ^ 4 *
          (β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ]) := fun σ hσ τ hτ h1 h2 ↦ by
    rw [hla]
    exact hT₂ he hm ht2 hMt hbt w (te' σ hσ h1) (te τ hτ h2) dA (by omega) (by omega)
      (by omega)
  have hK : ∀ σ ∈ s, ∀ τ ∈ s, ∀ ρ ∈ s, p₀ σ ≠ 0 → p₁ τ ≠ 0 → e ρ ≠ 0 →
      stressFloor ≤
        2 * ((2 * (t : ℝ) - 1 + 4 * (r : ℝ)) * ((t : ℝ) + 4 * (r : ℝ)) *
            (3 * (t : ℝ) - 1 + 4 * (r : ℝ))) ^ 4 *
          (β ^ 3 * wCum3 χ β (cube4 M) Cs[w, σ] Cs[w, τ] Ts[w, ρ]) :=
    fun σ hσ τ hτ ρ hρ h1 h2 h3 ↦
      hT₃ he hm ht3 htT hr hM hb hwin w (tp₀ σ hσ h1) (tp₁ τ hτ h2) (te ρ hρ h3)
  -- the comparison of the distances
  have hG := tube_comparison (p := la) (q := lb) (r := lc) (s := (t : ℝ))
    (p' := 2 * (t : ℝ) - 1 + 4 * (r : ℝ)) (s' := (t : ℝ) + 4 * (r : ℝ))
    (r' := 3 * (t : ℝ) - 1 + 4 * (r : ℝ)) (ua := (la ^ 2) ^ 4) (ub := (lb ^ 2) ^ 4)
    (uc := (lc ^ 2) ^ 4) (w := (la ^ 2) ^ 4)
    (P := ((2 * (t : ℝ) - 1 + 4 * (r : ℝ)) * ((t : ℝ) + 4 * (r : ℝ)) *
      (3 * (t : ℝ) - 1 + 4 * (r : ℝ))) ^ 4)
    (by linarith) (by rw [hla, hcar]; linarith) (by rw [hlb, hcbr]; linarith)
    (by rw [hlc, hccr]; linarith) (by rw [hlc, hccr]; linarith)
    (by linarith) (by linarith) (by linarith)
    (by rw [hla, hcar]; linarith) (by linarith) (by rw [hlc, hccr]; linarith)
    (by ring) (by ring) (by ring) (by ring) rfl
  have hua : 0 < (la ^ 2) ^ 4 := pow_pos (pow_pos hla0 2) 4
  have hub : 0 < (lb ^ 2) ^ 4 := pow_pos (pow_pos hlb0 2) 4
  have huc : 0 < (lc ^ 2) ^ 4 := pow_pos (pow_pos hlc0 2) 4
  have hP : 0 < ((2 * (t : ℝ) - 1 + 4 * (r : ℝ)) * ((t : ℝ) + 4 * (r : ℝ)) *
      (3 * (t : ℝ) - 1 + 4 * (r : ℝ))) ^ 4 :=
    pow_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) 4
  have hκ : 1 / ((lc ^ 2) ^ 4) ^ 2 * ((lc ^ 2) ^ 4) ^ 2 = 1 :=
    one_div_mul_cancel (pow_pos huc 2).ne'
  have main := excess_of_cell_bounds s p₀ p₁ q₀ q₁ e e'
    (fun σ τ ↦ β ^ 2 * wCov χ β (cube4 M) Cs[w, σ] Cs[w, τ])
    (fun σ τ ↦ β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ])
    (fun σ τ ρ ↦ β ^ 3 * wCum3 χ β (cube4 M) Cs[w, σ] Cs[w, τ] Ts[w, ρ])
    hua hub huc hua hP hα.le (by norm_num : (0 : ℝ) ≤ 101 / 100) (by norm_num : (0 : ℝ) ≤ 1)
    stressFloor_pos.le stressFloor_sq hκ hp₀ hp₁ hq₀ hq₁ he0 he'0 sp₀ sq₀ sp₁ sq₁ se se'
    hA hB hC hC' (fun σ hσ τ hτ h1 h2 ↦ ⟨(hDall σ hσ τ hτ h1 h2).1, (hDall σ hσ τ hτ h1 h2).2.1⟩)
    hK hG
  rw [hlc, hccr] at main
  refine ⟨main, fun hW₂ ↦ ?_⟩
  -- the positivity of the pair of the stress field
  have hU : 0 < (((ca : ℝ) + 4 * (r : ℝ)) ^ 2) ^ 4 := by
    have h5 : (0 : ℝ) < (ca : ℝ) + 4 * (r : ℝ) := by
      rw [hcar]
      linarith
    exact pow_pos (pow_pos h5 2) 4
  have h : W₂ * (W₂ * (5 * cubePairConst)) ≤ (((ca : ℝ) + 4 * (r : ℝ)) ^ 2) ^ 4 *
      ∑ σ ∈ s, e' σ * ∑ τ ∈ s, e τ *
        (β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ]) := by
    have h' := wsum2_ge s e' e
      (fun σ τ ↦ (((ca : ℝ) + 4 * (r : ℝ)) ^ 2) ^ 4 *
        (β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ]))
      (m := 5 * cubePairConst) he'0 he0
      (fun σ hσ τ hτ h1 h2 ↦ (hDall σ hσ τ hτ h1 h2).2.2)
    rw [wsum2_const_mul s e' e
      (fun σ τ ↦ β ^ 2 * wCov χ β (cube4 M) Ts[w, σ] Ts[w, τ])
      ((((ca : ℝ) + 4 * (r : ℝ)) ^ 2) ^ 4), se', se] at h'
    exact h'
  have hpos : 0 < W₂ * (W₂ * (5 * cubePairConst)) :=
    mul_pos hW₂ (mul_pos hW₂ (mul_pos (by norm_num) hα))
  by_contra hcon
  have h0 := not_lt.mp hcon
  have h9 := mul_nonneg hU.le (neg_nonneg.mpr h0)
  linarith

end Laws

end

end Aperanton.ExcessForWeightedSumsOverThreeThinTubesOfSU2AtTheLatticeScale4D
