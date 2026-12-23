/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WickEstimateForFourWilsonPlaquettesInAnAxialChart4D
import Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D
import Aperanton.LatticePlanarSquareCumulant4D

/-!
# The connected four-point function of four Wilson cubes in one axial chart

Namespace `Aperanton.ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's expectation `ymExpect4D` of SU(2) on an even torus, the orientation-symmetric cube
field `plaqCubeCellField`, and the connected four-site cumulant `connSiteCumulant4` in which
`hrem` of root 1227 and the floor of root 1224 are typed; the fourth cumulant `cum4` of four
marks and its Wick law (`fourth_wick_bound`, root 2282); the free pair law `free_pair` with the
lattice projection `globalProj`.

## What it proves

* `four_product`: a product of four real numbers against a product of four others.
* `quad`, `quadCost`, `free_quad`: THE FREE FOUR-CYCLES. The fourth cumulant of the marks of
  four faces of the chart of `z` is within `quadCost` of three times the sum of the three
  four-cycles of the values of the lattice projection.
* `fieldMean_cube`, `centred_source`: the mean the centred cube field subtracts is the mean of
  the cube field at every site; `β` times the centred cube field at a site is `-1/48` times the
  sum of the marks of the 24 faces of its cube.
* `cube_fourth`: THE CONNECTED FOUR-POINT FUNCTION AS A SUM OF FOURTH CUMULANTS OF MARKS, an
  identity at every `β` and every four sites: `β⁴` times `connSiteCumulant4` of the cube field
  is `48⁻⁴` times the sum over the faces of the four cubes of `cum4` of their marks.
* `quadKernel`, `cube_quad`, `cube_quad_lower`: THE LAW OF FOUR CUBES. For four sites of one
  chart, `β⁴` times Wilson's own connected four-point function of the cube field is within
  `quadCost / 16` of the kernel of four cubes, the mean over the faces of the four cubes of
  the free four-cycles; in particular it is at least the kernel less `quadCost / 16`.

## The domain of the theorems

SU(2) with its trace, an even torus `M = 2 m`, `m ≥ 2`; `cube_fourth` at every real `β` and
every four sites; the laws at every `β > 0`, four sites `z + x i` with `|x i| + 1 ≤ 2 d`, three
radii with `2 d + 2 K + 1 < r` and `32 (lineLength K)³ ≤ β` each. No separation of the four
sites is asked and no hypothesis of the measure.

## Its place

THE FIELD IT WORKS TOWARDS: `hrem` of `cubeFieldFourPointFloor_of_treeLevel_lower_remainder`
(root 1227): `cube_quad_lower` is its inequality at the lattice distances of one chart, with
the lattice four-cycle kernel in the place of the free continuum four-point function and
`1 / β` in the place of the window `g`.
-/

namespace Aperanton.ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D

open MeasureTheory Filter Topology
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

open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D hiding outer fourth
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D
open Aperanton.WickEstimateForFourWilsonPlaquettesInAnAxialChart4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls

open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D

open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D (source_at_sum)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (tile_at)
open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "P" => Plaquette4D N
local notation "S" => Site4D N
local notation "cen" => Aperanton.ClaySpecLatticeVariance4D.centred χ
local notation "kap4" => Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4 G₂ χ
variable {β : ℝ} {m : ℕ}
variable {K K₁ K₂ d : ℕ}

/-! ## Section 1. The free four-cycles -/

/-- A product of four real numbers against a product of four others. -/
theorem four_product {c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ ε B : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h₁ : |c₁ - d₁| ≤ ε) (h₂ : |c₂ - d₂| ≤ ε) (h₃ : |c₃ - d₃| ≤ ε) (h₄ : |c₄ - d₄| ≤ ε)
    (k₂ : |c₂| ≤ B) (k₃ : |c₃| ≤ B) (k₄ : |c₄| ≤ B)
    (l₁ : |d₁| ≤ 2) (l₂ : |d₂| ≤ 2) (l₃ : |d₃| ≤ 2) :
    |c₁ * c₂ * c₃ * c₄ - d₁ * d₂ * d₃ * d₄| ≤ ε * (B ^ 3 + 2 * B ^ 2 + 4 * B + 8) := by
  have e : c₁ * c₂ * c₃ * c₄ - d₁ * d₂ * d₃ * d₄ =
      (c₁ * c₂ * c₃ - d₁ * d₂ * d₃) * c₄ + d₁ * d₂ * d₃ * (c₄ - d₄) := by ring
  rw [e]
  have hq : 0 ≤ B ^ 2 + 2 * B + 4 := by
    have := sq_nonneg B
    linarith
  have a₁ : |(c₁ * c₂ * c₃ - d₁ * d₂ * d₃) * c₄| ≤ ε * (B ^ 2 + 2 * B + 4) * B := by
    rw [abs_mul]
    exact mul_le_mul (three_product hB hε h₁ h₂ h₃ k₂ k₃ l₁ l₂) k₄ (abs_nonneg _)
      (mul_nonneg hε hq)
  have a₂ : |d₁ * d₂ * d₃ * (c₄ - d₄)| ≤ 2 * 2 * 2 * ε := by
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul l₁ l₂ (abs_nonneg _) (by norm_num)) l₃
      (abs_nonneg _) (by norm_num)) h₄ (abs_nonneg _) (by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans_eq ?_)
  ring

/-- The free four-cycles of four faces: three times the sum of the three products of four
    values of the lattice projection around the three four-cycles. -/
def quad (a b c e : Face) : ℝ :=
  3 * (globalProj (basis a) b * globalProj (basis b) c * globalProj (basis c) e *
        globalProj (basis a) e +
      globalProj (basis a) b * globalProj (basis b) e * globalProj (basis c) e *
        globalProj (basis a) c +
      globalProj (basis a) c * globalProj (basis b) c * globalProj (basis b) e *
        globalProj (basis a) e)

/-- The error of the free four-cycles. -/
def quadCost (β : ℝ) (r K K₁ K₂ : ℕ) : ℝ :=
  Real.sqrt (wickError4 β r K K₁ K₂) +
    9 * (Real.sqrt (freeError β r K₂) *
      (Real.sqrt productPrice ^ 3 + 2 * Real.sqrt productPrice ^ 2 +
        4 * Real.sqrt productPrice + 8)) / 16

/-- **The free four-cycles.** The fourth cumulant of the marks of four faces of the chart of
    `z` is within `quadCost` of the free four-cycles of the faces. -/
theorem free_quad (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hr : 2 * d + 2 * K + 1 < r) (hr₁ : 2 * d + 2 * K₁ + 1 < r)
    (hr₂ : 2 * d + 2 * K₂ + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (ht₁ : 32 * (lineLength K₁ : ℝ) ^ 3 ≤ β)
    (ht₂ : 32 * (lineLength K₂ : ℝ) ^ 3 ≤ β)
    (z : S) {a₁ a₂ a₃ a₄ : Face} (h₁ : a₁.1 ∈ boxZ4 (2 * d)) (h₂ : a₂.1 ∈ boxZ4 (2 * d))
    (h₃ : a₃.1 ∈ boxZ4 (2 * d)) (h₄ : a₄.1 ∈ boxZ4 (2 * d)) :
    |cum4 β (liftFace z a₁) (liftFace z a₂) (liftFace z a₃) (liftFace z a₄) -
      quad a₁ a₂ a₃ a₄| ≤ quadCost β r K K₁ K₂ := by
  let v := chart r z
  let cc (j : Fin 3) (x y : Face) := corr β (frame v) j (liftFace z x) (liftFace z y)
  let gg (x y : Face) := 2 * globalProj (basis x) y
  have hw : |cum4 β (liftFace z a₁) (liftFace z a₂) (liftFace z a₃) (liftFace z a₄) -
      wick4 β v (liftFace z a₁) (liftFace z a₂) (liftFace z a₃) (liftFace z a₄)| ≤
      Real.sqrt (wickError4 β r K K₁ K₂) := by
    have h := fourth_wick_bound he hm hb hM hK hK₁ hK₂ hr hr₁ hr₂ ht ht₁ ht₂ z
      (planeTile a₁.2) (planeTile a₂.2) (planeTile a₃.2) (planeTile a₄.2) h₁ h₂ h₃ h₄
    simp only [tile_moved] at h
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt h)
  have fp (j : Fin 3) {x y : Face} (hx : x.1 ∈ boxZ4 (2 * d)) (hy : y.1 ∈ boxZ4 (2 * d)) :
      |cc j x y - gg x y| ≤ Real.sqrt (freeError β r K₂) := by
    have nx := (mem_boxZ4_iff _ _).mp hx
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
      (free_pair he hm hb hM hK₂ hr₂ ht₂ z j (q := x) (by omega) (p := y) hy))
  have hB (j : Fin 3) (x y : Face) : |cc j x y| ≤ Real.sqrt productPrice :=
    (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
      (corr_sq he hm hb (frame_cont v) j (liftFace z x) (liftFace z y)))
  have hG (x y : Face) : |gg x y| ≤ 2 := by
    change |2 * globalProj (basis x) y| ≤ 2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (proj_bound x y) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (mul_one _)
  have hX : 0 ≤ Real.sqrt (freeError β r K₂) := Real.sqrt_nonneg _
  have hP : 0 ≤ Real.sqrt productPrice := Real.sqrt_nonneg _
  have q₁ (j : Fin 3) := four_product hP hX (fp j h₁ h₂) (fp j h₂ h₃) (fp j h₃ h₄)
    (fp j h₁ h₄) (hB j a₂ a₃) (hB j a₃ a₄) (hB j a₁ a₄) (hG a₁ a₂) (hG a₂ a₃) (hG a₃ a₄)
  have q₂ (j : Fin 3) := four_product hP hX (fp j h₁ h₂) (fp j h₂ h₄) (fp j h₃ h₄)
    (fp j h₁ h₃) (hB j a₂ a₄) (hB j a₃ a₄) (hB j a₁ a₃) (hG a₁ a₂) (hG a₂ a₄) (hG a₃ a₄)
  have q₃ (j : Fin 3) := four_product hP hX (fp j h₁ h₃) (fp j h₂ h₃) (fp j h₂ h₄)
    (fp j h₁ h₄) (hB j a₂ a₃) (hB j a₂ a₄) (hB j a₁ a₄) (hG a₁ a₃) (hG a₂ a₃) (hG a₂ a₄)
  have hs : |∑ j : Fin 3,
      ((cc j a₁ a₂ * cc j a₂ a₃ * cc j a₃ a₄ * cc j a₁ a₄ -
          gg a₁ a₂ * gg a₂ a₃ * gg a₃ a₄ * gg a₁ a₄) +
        (cc j a₁ a₂ * cc j a₂ a₄ * cc j a₃ a₄ * cc j a₁ a₃ -
          gg a₁ a₂ * gg a₂ a₄ * gg a₃ a₄ * gg a₁ a₃) +
        (cc j a₁ a₃ * cc j a₂ a₃ * cc j a₂ a₄ * cc j a₁ a₄ -
          gg a₁ a₃ * gg a₂ a₃ * gg a₂ a₄ * gg a₁ a₄))| ≤
      9 * (Real.sqrt (freeError β r K₂) *
        (Real.sqrt productPrice ^ 3 + 2 * Real.sqrt productPrice ^ 2 +
          4 * Real.sqrt productPrice + 8)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (q₁ j) (q₂ j))) (q₃ j))).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h₅ : wick4 β v (liftFace z a₁) (liftFace z a₂) (liftFace z a₃) (liftFace z a₄) -
      quad a₁ a₂ a₃ a₄ =
      (∑ j : Fin 3,
        ((cc j a₁ a₂ * cc j a₂ a₃ * cc j a₃ a₄ * cc j a₁ a₄ -
            gg a₁ a₂ * gg a₂ a₃ * gg a₃ a₄ * gg a₁ a₄) +
          (cc j a₁ a₂ * cc j a₂ a₄ * cc j a₃ a₄ * cc j a₁ a₃ -
            gg a₁ a₂ * gg a₂ a₄ * gg a₃ a₄ * gg a₁ a₃) +
          (cc j a₁ a₃ * cc j a₂ a₃ * cc j a₂ a₄ * cc j a₁ a₄ -
            gg a₁ a₃ * gg a₂ a₃ * gg a₂ a₄ * gg a₁ a₄))) / 16 := by
    simp only [cc, gg, wick4, quad, Fin.sum_univ_three]
    ring
  refine (abs_sub_le _
    (wick4 β v (liftFace z a₁) (liftFace z a₂) (liftFace z a₃) (liftFace z a₄)) _).trans
    (add_le_add hw ?_)
  rw [h₅, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  exact div_le_div_of_nonneg_right hs (by norm_num)

/-! ## Section 2. The centred cube field and the marks of its faces -/

/-- The mean that the centred cube field subtracts is the mean of the cube field at every
    site. -/
theorem fieldMean_cube (β : ℝ) (z : S) :
    Aperanton.ClaySpecLatticeVariance4D.fieldMean χ β N (plaqCubeCellField χ) =
      mean β (plaqCubeCellField χ z) := by
  have hz : Continuous (plaqCubeCellField χ z : Ω → ℝ) := (cube z).continuous
  have h := ymExpect4D_shiftConfig (G := G₂) χ β z (plaqCubeCellField χ (0 + z))
  simp only [plaqCubeCellField_shift] at h
  rw [zero_add] at h
  unfold Aperanton.ClaySpecLatticeVariance4D.fieldMean
  exact h.trans (full β hz).symm

/-- `β` times the centred cube field at a site is `-1/48` times the sum of the marks of the
    faces of its cube. -/
theorem centred_source (β : ℝ) (z : S) (U : Ω) :
    β * cen β N (plaqCubeCellField χ) z U = -(48 : ℝ)⁻¹ * ∑ p, mark β (tile z p) U := by
  have h : β * (plaqCubeCellField χ z U - mean β (plaqCubeCellField χ z)) =
      -(48 : ℝ)⁻¹ * ∑ p, mark β (tile z p) U := source_at_sum β z U
  unfold Aperanton.ClaySpecLatticeVariance4D.centred
  rw [fieldMean_cube β z]
  exact h

/-! ## Section 3. Sums over the faces of cubes -/

theorem sum_pair_one {ι : Type*} [Fintype ι] (a b : ι → ι → ℝ) :
    ∑ q, ∑ p, ∑ u, ∑ w, a q p * b u w = (∑ q, ∑ p, a q p) * ∑ u, ∑ w, b u w := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem sum_pair_two {ι : Type*} [Fintype ι] (a b : ι → ι → ℝ) :
    ∑ q, ∑ p, ∑ u, ∑ w, a q u * b p w = (∑ q, ∑ u, a q u) * ∑ p, ∑ w, b p w := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem sum_pair_three {ι : Type*} [Fintype ι] (a b : ι → ι → ℝ) :
    ∑ q, ∑ p, ∑ u, ∑ w, a q w * b p u = (∑ q, ∑ w, a q w) * ∑ p, ∑ u, b p u := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- The mean of the product of the mark sums of two cubes. -/
theorem mean_two_sums (β : ℝ) (y z : S) :
    mean β (fun U ↦ (∑ q : CubeFace4D, mark β (tile y q) U) *
        ∑ p : CubeFace4D, mark β (tile z p) U) =
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, cov2 β (tile y q) (tile z p) := by
  let Zf (q p : CubeFace4D) (U : Ω) := pairMark β (tile y q) (tile z p) U
  have hh (U : Ω) : (∑ q : CubeFace4D, mark β (tile y q) U) *
      ∑ p : CubeFace4D, mark β (tile z p) U = ∑ q, ∑ p, Zf q p U := by
    simp only [Zf, pairMark, ← Finset.mul_sum, ← Finset.sum_mul]
  have hi (q p : CubeFace4D) (_ : p ∈ Finset.univ) : Integrable (Zf q p) (law M β) :=
    integrable β (pairMark_cont β _ _)
  have hi1 (q : CubeFace4D) (_ : q ∈ Finset.univ) :
      Integrable (fun U ↦ ∑ p, Zf q p U) (law M β) := integrable_finsetSum _ (hi q)
  unfold mean
  simp_rw [hh]
  rw [integral_finsetSum _ hi1]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ (hi q)]
  rfl

/-- The mean of the product of the mark sums of four cubes. -/
theorem mean_four_sums (β : ℝ) (σ : Fin 4 → S) :
    mean β (fun U ↦ (∑ q : CubeFace4D, mark β (tile (σ 0) q) U) *
        (∑ p : CubeFace4D, mark β (tile (σ 1) p) U) *
        (∑ u : CubeFace4D, mark β (tile (σ 2) u) U) *
        ∑ w : CubeFace4D, mark β (tile (σ 3) w) U) =
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        fourth β (tile (σ 0) q) (tile (σ 1) p) (tile (σ 2) u) (tile (σ 3) w) := by
  let Zf (q p u w : CubeFace4D) (U : Ω) :=
    mark β (tile (σ 0) q) U * tripleMark β (tile (σ 1) p) (tile (σ 2) u) (tile (σ 3) w) U
  have hh (U : Ω) : (∑ q : CubeFace4D, mark β (tile (σ 0) q) U) *
      (∑ p : CubeFace4D, mark β (tile (σ 1) p) U) *
      (∑ u : CubeFace4D, mark β (tile (σ 2) u) U) *
      ∑ w : CubeFace4D, mark β (tile (σ 3) w) U = ∑ q, ∑ p, ∑ u, ∑ w, Zf q p u w U := by
    simp only [Zf, tripleMark, pairMark, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hi (q p u w : CubeFace4D) (_ : w ∈ Finset.univ) :
      Integrable (Zf q p u w) (law M β) :=
    integrable β ((mark_cont β _).mul (tripleMark_cont β _ _ _))
  have hi3 (q p u : CubeFace4D) (_ : u ∈ Finset.univ) :
      Integrable (fun U ↦ ∑ w, Zf q p u w U) (law M β) := integrable_finsetSum _ (hi q p u)
  have hi2 (q p : CubeFace4D) (_ : p ∈ Finset.univ) :
      Integrable (fun U ↦ ∑ u, ∑ w, Zf q p u w U) (law M β) :=
    integrable_finsetSum _ (hi3 q p)
  have hi1 (q : CubeFace4D) (_ : q ∈ Finset.univ) :
      Integrable (fun U ↦ ∑ p, ∑ u, ∑ w, Zf q p u w U) (law M β) :=
    integrable_finsetSum _ (hi2 q)
  unfold mean
  simp_rw [hh]
  rw [integral_finsetSum _ hi1]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ (hi2 q)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ (hi3 q p)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum _ (hi q p u)]
  rfl

/-! ## Section 4. The connected four-point function of the cube field -/

/-- **The connected four-point function as a sum of fourth cumulants of marks.** At every `β`
    and every four sites, `β⁴` times Wilson's connected four-site cumulant of the cube field
    is `48⁻⁴` times the sum over the faces of the four cubes of the fourth cumulants of their
    marks. -/
theorem cube_fourth (β : ℝ) (σ : Fin 4 → S) :
    β ^ 4 * kap4 β N (plaqCubeCellField χ) σ =
      (48 ^ 4 : ℝ)⁻¹ * ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D,
        ∑ w : CubeFace4D,
          cum4 β (tile (σ 0) q) (tile (σ 1) p) (tile (σ 2) u) (tile (σ 3) w) := by
  let c (i : Fin 4) (U : Ω) := cen β N (plaqCubeCellField χ) (σ i) U
  let A (i : Fin 4) (U : Ω) := ∑ p : CubeFace4D, mark β (tile (σ i) p) U
  have hc (i : Fin 4) : Continuous (c i) := by
    change Continuous (fun U : Ω ↦ plaqCubeCellField χ (σ i) U -
      Aperanton.ClaySpecLatticeVariance4D.fieldMean χ β N (plaqCubeCellField χ))
    exact (cube (σ i)).continuous.sub continuous_const
  have hs (i : Fin 4) (U : Ω) : β * c i U = -(48 : ℝ)⁻¹ * A i U := centred_source β (σ i) U
  have e4 : β ^ 4 * ymExpect4D G₂ χ β N
      (fun U ↦ ∏ i : Fin 4, cen β N (plaqCubeCellField χ) (σ i) U) =
      (48 ^ 4 : ℝ)⁻¹ * mean β (fun U ↦ A 0 U * A 1 U * A 2 U * A 3 U) := by
    have h0 : Continuous (fun U : Ω ↦ c 0 U * c 1 U * c 2 U * c 3 U) :=
      (((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3)
    have e : (fun U : Ω ↦ ∏ i : Fin 4, cen β N (plaqCubeCellField χ) (σ i) U) =
        fun U ↦ c 0 U * c 1 U * c 2 U * c 3 U := by
      funext U
      simp only [Fin.prod_univ_four, c]
    rw [e, ← full β h0]
    unfold mean
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change β ^ 4 * (c 0 U * c 1 U * c 2 U * c 3 U) =
      (48 ^ 4 : ℝ)⁻¹ * (A 0 U * A 1 U * A 2 U * A 3 U)
    have e' : β ^ 4 * (c 0 U * c 1 U * c 2 U * c 3 U) =
        β * c 0 U * (β * c 1 U) * (β * c 2 U) * (β * c 3 U) := by ring
    rw [e', hs 0 U, hs 1 U, hs 2 U, hs 3 U]
    ring
  have e2 (i j : Fin 4) : β ^ 2 * ymExpect4D G₂ χ β N
      (fun U ↦ cen β N (plaqCubeCellField χ) (σ i) U *
        cen β N (plaqCubeCellField χ) (σ j) U) =
      (48 ^ 2 : ℝ)⁻¹ * mean β (fun U ↦ A i U * A j U) := by
    have h0 : Continuous (fun U : Ω ↦ c i U * c j U) := (hc i).mul (hc j)
    change β ^ 2 * ymExpect4D G₂ χ β N (fun U ↦ c i U * c j U) = _
    rw [← full β h0]
    unfold mean
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change β ^ 2 * (c i U * c j U) = (48 ^ 2 : ℝ)⁻¹ * (A i U * A j U)
    have e' : β ^ 2 * (c i U * c j U) = β * c i U * (β * c j U) := by ring
    rw [e', hs i U, hs j U]
    ring
  have ep : ∀ X Y : ℝ, β ^ 4 * (X * Y) = β ^ 2 * X * (β ^ 2 * Y) := fun X Y ↦ by ring
  have p (i j k l : Fin 4) : β ^ 4 * (ymExpect4D G₂ χ β N
      (fun U ↦ cen β N (plaqCubeCellField χ) (σ i) U *
        cen β N (plaqCubeCellField χ) (σ j) U) *
      ymExpect4D G₂ χ β N
      (fun U ↦ cen β N (plaqCubeCellField χ) (σ k) U *
        cen β N (plaqCubeCellField χ) (σ l) U)) =
      (48 ^ 4 : ℝ)⁻¹ * (mean β (fun U ↦ A i U * A j U) * mean β (fun U ↦ A k U * A l U)) := by
    rw [ep, e2 i j, e2 k l]
    ring
  have m4 : mean β (fun U ↦ A 0 U * A 1 U * A 2 U * A 3 U) =
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        fourth β (tile (σ 0) q) (tile (σ 1) p) (tile (σ 2) u) (tile (σ 3) w) :=
    mean_four_sums β σ
  have m2 (i j : Fin 4) : mean β (fun U ↦ A i U * A j U) =
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, cov2 β (tile (σ i) q) (tile (σ j) p) :=
    mean_two_sums β (σ i) (σ j)
  have hsum : ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
      cum4 β (tile (σ 0) q) (tile (σ 1) p) (tile (σ 2) u) (tile (σ 3) w) =
      (∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
        fourth β (tile (σ 0) q) (tile (σ 1) p) (tile (σ 2) u) (tile (σ 3) w)) -
      (∑ q : CubeFace4D, ∑ p : CubeFace4D, cov2 β (tile (σ 0) q) (tile (σ 1) p)) *
        (∑ q : CubeFace4D, ∑ p : CubeFace4D, cov2 β (tile (σ 2) q) (tile (σ 3) p)) -
      (∑ q : CubeFace4D, ∑ p : CubeFace4D, cov2 β (tile (σ 0) q) (tile (σ 2) p)) *
        (∑ q : CubeFace4D, ∑ p : CubeFace4D, cov2 β (tile (σ 1) q) (tile (σ 3) p)) -
      (∑ q : CubeFace4D, ∑ p : CubeFace4D, cov2 β (tile (σ 0) q) (tile (σ 3) p)) *
        (∑ q : CubeFace4D, ∑ p : CubeFace4D, cov2 β (tile (σ 1) q) (tile (σ 2) p)) := by
    rw [← sum_pair_one (fun q p ↦ cov2 β (tile (σ 0) q) (tile (σ 1) p))
        (fun u w ↦ cov2 β (tile (σ 2) u) (tile (σ 3) w)),
      ← sum_pair_two (fun q u ↦ cov2 β (tile (σ 0) q) (tile (σ 2) u))
        (fun p w ↦ cov2 β (tile (σ 1) p) (tile (σ 3) w)),
      ← sum_pair_three (fun q w ↦ cov2 β (tile (σ 0) q) (tile (σ 3) w))
        (fun p u ↦ cov2 β (tile (σ 1) p) (tile (σ 2) u))]
    simp only [cum4, Finset.sum_sub_distrib]
  unfold Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4
  rw [mul_sub, mul_sub, mul_sub, e4, p 0 1 2 3, p 0 2 1 3, p 0 3 1 2, m4, m2 0 1, m2 2 3,
    m2 0 2, m2 1 3, m2 0 3, m2 1 2, hsum]
  ring

/-! ## Section 5. The law of four cubes -/

/-- The kernel of four cubes: `48⁻⁴` times the sum over the faces of the four cubes of the
    free four-cycles. -/
def quadKernel (x₀ x₁ x₂ x₃ : SiteZ4) : ℝ :=
  (48 ^ 4 : ℝ)⁻¹ * ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D, ∑ w : CubeFace4D,
    quad (cubeFace x₀ q) (cubeFace x₁ p) (cubeFace x₂ u) (cubeFace x₃ w)

/-- **The law of four cubes.** `β⁴` times Wilson's connected four-point function of the cube
    field at the sites `z + x i` is within `quadCost / 16` of the kernel of four cubes. -/
theorem cube_quad (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hr : 2 * d + 2 * K + 1 < r) (hr₁ : 2 * d + 2 * K₁ + 1 < r)
    (hr₂ : 2 * d + 2 * K₂ + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (ht₁ : 32 * (lineLength K₁ : ℝ) ^ 3 ≤ β)
    (ht₂ : 32 * (lineLength K₂ : ℝ) ^ 3 ≤ β)
    (z : S) {x : Fin 4 → SiteZ4} (hx : ∀ i, infNormZ4 (x i) + 1 ≤ 2 * d) :
    |β ^ 4 * kap4 β N (plaqCubeCellField χ) (fun i ↦ atSite z (x i)) -
      quadKernel (x 0) (x 1) (x 2) (x 3)| ≤ quadCost β r K K₁ K₂ / 16 := by
  let f (q p u w : CubeFace4D) :=
    cum4 β (tile (atSite z (x 0)) q) (tile (atSite z (x 1)) p) (tile (atSite z (x 2)) u)
        (tile (atSite z (x 3)) w) -
      quad (cubeFace (x 0) q) (cubeFace (x 1) p) (cubeFace (x 2) u) (cubeFace (x 3) w)
  have hf (q p u w : CubeFace4D) : |f q p u w| ≤ quadCost β r K K₁ K₂ := by
    simp only [f, tile_face]
    exact free_quad he hm hb hM hK hK₁ hK₂ hr hr₁ hr₂ ht ht₁ ht₂ z (cubeFace_mem (hx 0) q)
      (cubeFace_mem (hx 1) p) (cubeFace_mem (hx 2) u) (cubeFace_mem (hx 3) w)
  have e : β ^ 4 * kap4 β N (plaqCubeCellField χ) (fun i ↦ atSite z (x i)) -
      quadKernel (x 0) (x 1) (x 2) (x 3) =
      (48 ^ 4 : ℝ)⁻¹ * ∑ q, ∑ p, ∑ u, ∑ w, f q p u w := by
    rw [cube_fourth]
    simp only [f, quadKernel, Finset.sum_sub_distrib, mul_sub]
  have hs : |∑ q, ∑ p, ∑ u, ∑ w, f q p u w| ≤
      24 * (24 * (24 * (24 * quadCost β r K K₁ K₂))) := by
    have h4 (q p u : CubeFace4D) : |∑ w, f q p u w| ≤ 24 * quadCost β r K K₁ K₂ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun w _ ↦ hf q p u w).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
      norm_num
    have h3 (q p : CubeFace4D) : |∑ u, ∑ w, f q p u w| ≤
        24 * (24 * quadCost β r K K₁ K₂) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun u _ ↦ h4 q p u).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
      norm_num
    have h2 (q : CubeFace4D) : |∑ p, ∑ u, ∑ w, f q p u w| ≤
        24 * (24 * (24 * quadCost β r K K₁ K₂)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun p _ ↦ h3 q p).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
      norm_num
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun q _ ↦ h2 q).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
    norm_num
  rw [e, abs_mul]
  refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq ?_
  rw [abs_of_pos (by positivity)]
  ring

/-- **The lower bound of four cubes.** `β⁴` times Wilson's connected four-point function of the
    cube field at the sites `z + x i` is at least the kernel of four cubes less
    `quadCost / 16`. -/
theorem cube_quad_lower (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hr : 2 * d + 2 * K + 1 < r) (hr₁ : 2 * d + 2 * K₁ + 1 < r)
    (hr₂ : 2 * d + 2 * K₂ + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (ht₁ : 32 * (lineLength K₁ : ℝ) ^ 3 ≤ β)
    (ht₂ : 32 * (lineLength K₂ : ℝ) ^ 3 ≤ β)
    (z : S) {x : Fin 4 → SiteZ4} (hx : ∀ i, infNormZ4 (x i) + 1 ≤ 2 * d) :
    quadKernel (x 0) (x 1) (x 2) (x 3) - quadCost β r K K₁ K₂ / 16 ≤
      β ^ 4 * kap4 β N (plaqCubeCellField χ) (fun i ↦ atSite z (x i)) := by
  have h := cube_quad he hm hb hM hK hK₁ hK₂ hr hr₁ hr₂ ht ht₁ ht₂ z hx
  have h' := (abs_le.mp h).1
  linarith only [h']

end

end Aperanton.ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D
