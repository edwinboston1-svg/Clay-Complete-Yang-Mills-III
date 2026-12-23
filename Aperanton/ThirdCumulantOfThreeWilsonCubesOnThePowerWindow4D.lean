/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D
import Aperanton.NegativeThirdCumulantOfASeparatedCubePairWithTheActionOnThePowerWindow4D

/-!
# The third cumulant of three Wilson cubes on the power window

Namespace `Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's measure of SU(2) on an even torus through `ymExpect4D`: the third joint cumulant
`wCum3` (root 2212) of three cube fields `plaqCubeCellField`, and of the trace of one
plaquette with two cube fields; the Wick law of three plaquettes (`third_wick_bound`) and the
signed pair of the lattice projection (`free_pair`).

## What it proves

* `free_triple`: the third cumulant of the marks of three faces of one chart is within
  `tripleCost` of `tri a b c`, three times the product of the three values of the lattice
  projection around the triangle of the faces.
* `wCum3_centred`: the third joint cumulant of three continuous functions is the mean of the
  product of the three centred functions.
* `cube_third`, `face_cube_cube_third`: `β³` times the third cumulant of three cube fields is
  `-(48³)⁻¹` times the sum over the faces of the three cubes of the third cumulants of their
  marks; with the trace of one plaquette in the place of the first cube field the factor is
  `-(48²)⁻¹`.
* `cube_triple`: THE LAW OF THREE CUBES. `β³` times the third cumulant of the cube fields at
  `z + x₁`, `z + x₂`, `z + x₃` is within `tripleCost / 8` of `tripleKernel x₁ x₂ x₃`.
* `face_cube_cube`: THE LAW OF ONE PLAQUETTE AND TWO CUBES, within `tripleCost / 4` of
  `planeKernel a x₂ x₃`.
* `triple_scale`: on the window `β ≥ T³⁰⁰` with the radii `T⁷` and `T³⁶`:
  `T³ tripleCost ≤ tripleCost 1 6 1 1`.
* `all_triples`, `all_face_cube_cube`: THE TWO LAWS ON THE POWER WINDOW: for `T ≥ 2`, an even
  side `M ≥ 16 T³⁶` and `β ≥ T³⁰⁰`, the errors are at most `tripleCost 1 6 1 1 / (8 T³)` and
  `tripleCost 1 6 1 1 / (4 T³)` at all displacements below `8 T`.

## The domain of the theorems

SU(2) with its trace, an even torus `M = 2 m`, `m ≥ 2`; the unscaled laws at every `β > 0`
with the radii of `third_wick_bound`; the scaled laws at `β ≥ T³⁰⁰`, `T ≥ 2`,
`M ≥ 16 T³⁶`, displacements of sup norm below `8 T`. No separation of the three cubes is
asked. No statement is made on the size of the two kernels.

## Its place

THE FIELD IT WORKS TOWARDS: the third cumulant in the three-point floor of a reflected pair
(`ReflectedThreePointFloorAt`, root 2219), whose conclusion is the last conjunct of
`CoverSpanningCutSetLayer2AHyp` (root 626). The law of three cubes holds the floor's third
cumulant with a cube field as its third function; the law of one plaquette and two cubes holds
it with the field of one plane as its third function.
-/

namespace Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D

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

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "P" => Plaquette4D N
local notation "S" => Site4D N
variable {β : ℝ} {m : ℕ}
variable {K K₁ d T : ℕ}

/-! ## Section 1. The free value of the third cumulant of three marks -/

/-- A product of three real numbers against a product of three others. -/
theorem three_product {c₁ c₂ c₃ d₁ d₂ d₃ ε B : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h₁ : |c₁ - d₁| ≤ ε) (h₂ : |c₂ - d₂| ≤ ε) (h₃ : |c₃ - d₃| ≤ ε)
    (k₂ : |c₂| ≤ B) (k₃ : |c₃| ≤ B) (l₁ : |d₁| ≤ 2) (l₂ : |d₂| ≤ 2) :
    |c₁ * c₂ * c₃ - d₁ * d₂ * d₃| ≤ ε * (B ^ 2 + 2 * B + 4) := by
  have e : c₁ * c₂ * c₃ - d₁ * d₂ * d₃ =
      (c₁ - d₁) * (c₂ * c₃) + (d₁ * ((c₂ - d₂) * c₃) + d₁ * d₂ * (c₃ - d₃)) := by ring
  rw [e]
  have a₁ : |(c₁ - d₁) * (c₂ * c₃)| ≤ ε * (B * B) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul h₁ (mul_le_mul k₂ k₃ (abs_nonneg _) hB)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hε
  have a₂ : |d₁ * ((c₂ - d₂) * c₃)| ≤ 2 * (ε * B) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul l₁ (mul_le_mul h₂ k₃ (abs_nonneg _) hε)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  have a₃ : |d₁ * d₂ * (c₃ - d₃)| ≤ 2 * 2 * ε := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul l₁ l₂ (abs_nonneg _) (by norm_num)) h₃ (abs_nonneg _)
      (by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add a₁ ((abs_add_le _ _).trans
    (add_le_add a₂ a₃))).trans_eq ?_)
  ring

/-- The value of the lattice projection between two faces is at most one. -/
theorem proj_bound (q p : Face) : |globalProj (basis q) p| ≤ 1 :=
  (basis_bound _ _).trans ((global_norm _).trans_eq (basis_norm _))

/-- The free triangle of three faces: three times the product of the three values of the
    lattice projection around the triangle. -/
def tri (a b c : Face) : ℝ :=
  3 * (globalProj (basis a) b * globalProj (basis b) c * globalProj (basis c) a)

/-- The error of the free triangle. -/
def tripleCost (β : ℝ) (r K K₁ : ℕ) : ℝ :=
  Real.sqrt (wickError3 β r K K₁) +
    3 * (Real.sqrt (freeError β r K₁) *
      (Real.sqrt productPrice ^ 2 + 2 * Real.sqrt productPrice + 4)) / 8

/-- **The free triangle.** The third cumulant of the marks of three faces of the chart of `z`
    is within `tripleCost` of the free triangle of the faces. -/
theorem free_triple (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁) (hr : 2 * d + 2 * K + 1 < r) (hr₁ : 2 * d + 2 * K₁ + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (ht₁ : 32 * (lineLength K₁ : ℝ) ^ 3 ≤ β)
    (z : S) {a b c : Face} (ha : a.1 ∈ boxZ4 (2 * d)) (hb' : b.1 ∈ boxZ4 (2 * d))
    (hc : c.1 ∈ boxZ4 (2 * d)) :
    |third β (liftFace z a) (liftFace z b) (liftFace z c) - tri a b c| ≤
      tripleCost β r K K₁ := by
  let v := chart r z
  have na := (mem_boxZ4_iff _ _).mp ha
  have nb := (mem_boxZ4_iff _ _).mp hb'
  have nc := (mem_boxZ4_iff _ _).mp hc
  have h₁ : |third β (liftFace z a) (liftFace z b) (liftFace z c) -
      wick3 β v (liftFace z a) (liftFace z b) (liftFace z c)| ≤
      Real.sqrt (wickError3 β r K K₁) := by
    have h := third_wick_bound he hm hb hM hK hK₁ hr hr₁ ht ht₁ z
      (planeTile a.2) (planeTile b.2) (planeTile c.2) ha hb' hc
    simp only [tile_moved] at h
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt h)
  have f₁ (j : Fin 3) : |corr β (frame v) j (liftFace z a) (liftFace z b) -
      2 * globalProj (basis a) b| ≤ Real.sqrt (freeError β r K₁) :=
    (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
      (free_pair he hm hb hM hK₁ hr₁ ht₁ z j (q := a) (by omega) (p := b) hb'))
  have f₂ (j : Fin 3) : |corr β (frame v) j (liftFace z b) (liftFace z c) -
      2 * globalProj (basis b) c| ≤ Real.sqrt (freeError β r K₁) :=
    (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
      (free_pair he hm hb hM hK₁ hr₁ ht₁ z j (q := b) (by omega) (p := c) hc))
  have f₃ (j : Fin 3) : |corr β (frame v) j (liftFace z c) (liftFace z a) -
      2 * globalProj (basis c) a| ≤ Real.sqrt (freeError β r K₁) :=
    (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
      (free_pair he hm hb hM hK₁ hr₁ ht₁ z j (q := c) (by omega) (p := a) ha))
  have hB (j : Fin 3) (p q : P) : |corr β (frame v) j p q| ≤ Real.sqrt productPrice :=
    (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
      (corr_sq he hm hb (frame_cont v) j p q))
  have hG (q p : Face) : |2 * globalProj (basis q) p| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (proj_bound q p) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (mul_one _)
  have h₃ (j : Fin 3) :
      |corr β (frame v) j (liftFace z a) (liftFace z b) *
          corr β (frame v) j (liftFace z b) (liftFace z c) *
          corr β (frame v) j (liftFace z c) (liftFace z a) -
        2 * globalProj (basis a) b * (2 * globalProj (basis b) c) *
          (2 * globalProj (basis c) a)| ≤
      Real.sqrt (freeError β r K₁) *
        (Real.sqrt productPrice ^ 2 + 2 * Real.sqrt productPrice + 4) :=
    three_product (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (f₁ j) (f₂ j) (f₃ j)
      (hB j _ _) (hB j _ _) (hG a b) (hG b c)
  have h₄ : |∑ j : Fin 3,
      (corr β (frame v) j (liftFace z a) (liftFace z b) *
          corr β (frame v) j (liftFace z b) (liftFace z c) *
          corr β (frame v) j (liftFace z c) (liftFace z a) -
        2 * globalProj (basis a) b * (2 * globalProj (basis b) c) *
          (2 * globalProj (basis c) a))| ≤
      3 * (Real.sqrt (freeError β r K₁) *
        (Real.sqrt productPrice ^ 2 + 2 * Real.sqrt productPrice + 4)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ h₃ j).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h₅ : wick3 β v (liftFace z a) (liftFace z b) (liftFace z c) - tri a b c =
      (∑ j : Fin 3,
        (corr β (frame v) j (liftFace z a) (liftFace z b) *
            corr β (frame v) j (liftFace z b) (liftFace z c) *
            corr β (frame v) j (liftFace z c) (liftFace z a) -
          2 * globalProj (basis a) b * (2 * globalProj (basis b) c) *
            (2 * globalProj (basis c) a))) / 8 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold wick3 tri
    push_cast
    ring
  refine (abs_sub_le _ (wick3 β v (liftFace z a) (liftFace z b) (liftFace z c)) _).trans
    (add_le_add h₁ ?_)
  rw [h₅, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  exact div_le_div_of_nonneg_right h₄ (by norm_num)

/-! ## Section 2. The third cumulant of three functions as a mean of centred functions -/

/-- The third joint cumulant of three continuous functions is the mean of the product of the
    three centred functions. -/
theorem wCum3_centred {X Y Z : Ω → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (hZ : Continuous Z) :
    wCum3 χ β N X Y Z =
      ∫ U, (X U - mean β X) * (Y U - mean β Y) * (Z U - mean β Z) ∂law M β := by
  have h3 : Continuous (fun U : Ω ↦ X U * Y U * Z U) := (hX.mul hY).mul hZ
  have hxy : Continuous (fun U : Ω ↦ X U * Y U) := hX.mul hY
  have hxz : Continuous (fun U : Ω ↦ X U * Z U) := hX.mul hZ
  have hyz : Continuous (fun U : Ω ↦ Y U * Z U) := hY.mul hZ
  obtain ⟨a, ha⟩ : ∃ a : ℝ, mean β X = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, mean β Y = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, mean β Z = c := ⟨_, rfl⟩
  have ea : ymExpect4D G₂ χ β N X = a := (full β hX).symm.trans ha
  have eb : ymExpect4D G₂ χ β N Y = b := (full β hY).symm.trans hb
  have ec : ymExpect4D G₂ χ β N Z = c := (full β hZ).symm.trans hc
  have hpt (U : Ω) : (X U - a) * (Y U - b) * (Z U - c) =
      X U * Y U * Z U - c * (X U * Y U) - b * (X U * Z U) - a * (Y U * Z U) +
        a * b * Z U + a * c * Y U + b * c * X U - a * b * c := by ring
  have i3 := integrable β h3
  have ixy : Integrable (fun U : Ω ↦ c * (X U * Y U)) (law M β) :=
    (integrable β hxy).const_mul c
  have ixz : Integrable (fun U : Ω ↦ b * (X U * Z U)) (law M β) :=
    (integrable β hxz).const_mul b
  have iyz : Integrable (fun U : Ω ↦ a * (Y U * Z U)) (law M β) :=
    (integrable β hyz).const_mul a
  have iz : Integrable (fun U : Ω ↦ a * b * Z U) (law M β) :=
    (integrable β hZ).const_mul (a * b)
  have iy : Integrable (fun U : Ω ↦ a * c * Y U) (law M β) :=
    (integrable β hY).const_mul (a * c)
  have ix : Integrable (fun U : Ω ↦ b * c * X U) (law M β) :=
    (integrable β hX).const_mul (b * c)
  have t1 : Integrable (fun U : Ω ↦ X U * Y U * Z U - c * (X U * Y U)) (law M β) :=
    i3.sub ixy
  have t2 : Integrable (fun U : Ω ↦ X U * Y U * Z U - c * (X U * Y U) - b * (X U * Z U))
      (law M β) := t1.sub ixz
  have t3 : Integrable (fun U : Ω ↦ X U * Y U * Z U - c * (X U * Y U) - b * (X U * Z U) -
      a * (Y U * Z U)) (law M β) := t2.sub iyz
  have t4 : Integrable (fun U : Ω ↦ X U * Y U * Z U - c * (X U * Y U) - b * (X U * Z U) -
      a * (Y U * Z U) + a * b * Z U) (law M β) := t3.add iz
  have t5 : Integrable (fun U : Ω ↦ X U * Y U * Z U - c * (X U * Y U) - b * (X U * Z U) -
      a * (Y U * Z U) + a * b * Z U + a * c * Y U) (law M β) := t4.add iy
  have t6 : Integrable (fun U : Ω ↦ X U * Y U * Z U - c * (X U * Y U) - b * (X U * Z U) -
      a * (Y U * Z U) + a * b * Z U + a * c * Y U + b * c * X U) (law M β) := t5.add ix
  have fa : (∫ U, X U ∂law M β) = a := ha
  have fb : (∫ U, Y U ∂law M β) = b := hb
  have fc : (∫ U, Z U ∂law M β) = c := hc
  rw [ha, hb, hc]
  simp_rw [hpt]
  rw [integral_sub t6 (integrable_const _), integral_add t5 ix, integral_add t4 iy,
    integral_add t3 iz, integral_sub t2 iyz, integral_sub t1 ixz, integral_sub i3 ixy,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  unfold wCum3
  rw [ea, eb, ec, ← full β h3, ← full β hxy, ← full β hxz, ← full β hyz, fa, fb, fc]
  ring

/-- The centred trace of a plaquette times `β` is the opposite of its mark. -/
theorem face_source (β : ℝ) (p : P) (U : Ω) :
    β * (face p U - mean β (face p)) = -mark β p U := by
  have hd : mean β (fun V ↦ β * defect p V) = β * (2 - mean β (face p)) := by
    unfold mean defect
    rw [integral_const_mul, integral_sub (integrable_const _) (integrable β (face_cont p))]
    simp only [integral_const, probReal_univ, one_smul]
  unfold mark
  rw [hd]
  unfold defect
  ring

/-! ## Section 3. Three cubes, and one plaquette with two cubes -/

/-- `β³` times the third cumulant of three cube fields is `-(48³)⁻¹` times the sum over the
    faces of the three cubes of the third cumulants of their marks. -/
theorem cube_third (β : ℝ) (z₁ z₂ z₃ : S) :
    β ^ 3 * wCum3 χ β N (plaqCubeCellField χ z₁) (plaqCubeCellField χ z₂)
        (plaqCubeCellField χ z₃) =
      (-(48 ^ 3 : ℝ)⁻¹) * ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D,
        third β (tile z₁ q) (tile z₂ p) (tile z₃ u) := by
  have hX : Continuous (plaqCubeCellField χ z₁ : Ω → ℝ) := (cube z₁).continuous
  have hY : Continuous (plaqCubeCellField χ z₂ : Ω → ℝ) := (cube z₂).continuous
  have hZ : Continuous (plaqCubeCellField χ z₃ : Ω → ℝ) := (cube z₃).continuous
  rw [wCum3_centred hX hY hZ, ← integral_const_mul]
  let Zf (q p u : CubeFace4D) (U : Ω) :=
    mark β (tile z₁ q) U * pairMark β (tile z₂ p) (tile z₃ u) U
  have hh (U : Ω) : β ^ 3 * ((plaqCubeCellField χ z₁ U - mean β (plaqCubeCellField χ z₁)) *
      (plaqCubeCellField χ z₂ U - mean β (plaqCubeCellField χ z₂)) *
      (plaqCubeCellField χ z₃ U - mean β (plaqCubeCellField χ z₃))) =
      (-(48 ^ 3 : ℝ)⁻¹) * ∑ q, ∑ p, ∑ u, Zf q p u U := by
    have s₁ : β * (plaqCubeCellField χ z₁ U - mean β (plaqCubeCellField χ z₁)) =
        -(48 : ℝ)⁻¹ * ∑ p, mark β (tile z₁ p) U := source_at_sum β z₁ U
    have s₂ : β * (plaqCubeCellField χ z₂ U - mean β (plaqCubeCellField χ z₂)) =
        -(48 : ℝ)⁻¹ * ∑ p, mark β (tile z₂ p) U := source_at_sum β z₂ U
    have s₃ : β * (plaqCubeCellField χ z₃ U - mean β (plaqCubeCellField χ z₃)) =
        -(48 : ℝ)⁻¹ * ∑ p, mark β (tile z₃ p) U := source_at_sum β z₃ U
    have e : β ^ 3 * ((plaqCubeCellField χ z₁ U - mean β (plaqCubeCellField χ z₁)) *
        (plaqCubeCellField χ z₂ U - mean β (plaqCubeCellField χ z₂)) *
        (plaqCubeCellField χ z₃ U - mean β (plaqCubeCellField χ z₃))) =
        β * (plaqCubeCellField χ z₁ U - mean β (plaqCubeCellField χ z₁)) *
          (β * (plaqCubeCellField χ z₂ U - mean β (plaqCubeCellField χ z₂))) *
          (β * (plaqCubeCellField χ z₃ U - mean β (plaqCubeCellField χ z₃))) := by ring
    rw [e, s₁, s₂, s₃]
    simp only [Zf, pairMark, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  simp_rw [hh]
  have hi (q p u : CubeFace4D) (_ : u ∈ Finset.univ) : Integrable (Zf q p u) (law M β) :=
    integrable β ((mark_cont β _).mul (pairMark_cont β _ _))
  have hi2 (q p : CubeFace4D) (_ : p ∈ Finset.univ) :
      Integrable (fun U ↦ ∑ u, Zf q p u U) (law M β) := integrable_finsetSum _ (hi q p)
  have hi1 (q : CubeFace4D) (_ : q ∈ Finset.univ) :
      Integrable (fun U ↦ ∑ p, ∑ u, Zf q p u U) (law M β) := integrable_finsetSum _ (hi2 q)
  rw [integral_const_mul, integral_finsetSum _ hi1]
  congr 1
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [integral_finsetSum _ (hi2 q)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [integral_finsetSum _ (hi q p)]
  rfl

/-- `β³` times the third cumulant of the trace of one plaquette and two cube fields is
    `-(48²)⁻¹` times the sum over the faces of the two cubes of the third cumulants of the
    marks. -/
theorem face_cube_cube_third (β : ℝ) (p : P) (z₂ z₃ : S) :
    β ^ 3 * wCum3 χ β N (face p) (plaqCubeCellField χ z₂) (plaqCubeCellField χ z₃) =
      (-(48 ^ 2 : ℝ)⁻¹) * ∑ q : CubeFace4D, ∑ u : CubeFace4D,
        third β p (tile z₂ q) (tile z₃ u) := by
  have hY : Continuous (plaqCubeCellField χ z₂ : Ω → ℝ) := (cube z₂).continuous
  have hZ : Continuous (plaqCubeCellField χ z₃ : Ω → ℝ) := (cube z₃).continuous
  rw [wCum3_centred (face_cont p) hY hZ, ← integral_const_mul]
  let Zf (q u : CubeFace4D) (U : Ω) := mark β p U * pairMark β (tile z₂ q) (tile z₃ u) U
  have hh (U : Ω) : β ^ 3 * ((face p U - mean β (face p)) *
      (plaqCubeCellField χ z₂ U - mean β (plaqCubeCellField χ z₂)) *
      (plaqCubeCellField χ z₃ U - mean β (plaqCubeCellField χ z₃))) =
      (-(48 ^ 2 : ℝ)⁻¹) * ∑ q, ∑ u, Zf q u U := by
    have s₁ := face_source β p U
    have s₂ : β * (plaqCubeCellField χ z₂ U - mean β (plaqCubeCellField χ z₂)) =
        -(48 : ℝ)⁻¹ * ∑ p, mark β (tile z₂ p) U := source_at_sum β z₂ U
    have s₃ : β * (plaqCubeCellField χ z₃ U - mean β (plaqCubeCellField χ z₃)) =
        -(48 : ℝ)⁻¹ * ∑ p, mark β (tile z₃ p) U := source_at_sum β z₃ U
    have e : β ^ 3 * ((face p U - mean β (face p)) *
        (plaqCubeCellField χ z₂ U - mean β (plaqCubeCellField χ z₂)) *
        (plaqCubeCellField χ z₃ U - mean β (plaqCubeCellField χ z₃))) =
        β * (face p U - mean β (face p)) *
          (β * (plaqCubeCellField χ z₂ U - mean β (plaqCubeCellField χ z₂))) *
          (β * (plaqCubeCellField χ z₃ U - mean β (plaqCubeCellField χ z₃))) := by ring
    rw [e, s₁, s₂, s₃]
    simp only [Zf, pairMark, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  simp_rw [hh]
  have hi (q u : CubeFace4D) (_ : u ∈ Finset.univ) : Integrable (Zf q u) (law M β) :=
    integrable β ((mark_cont β _).mul (pairMark_cont β _ _))
  have hi1 (q : CubeFace4D) (_ : q ∈ Finset.univ) :
      Integrable (fun U ↦ ∑ u, Zf q u U) (law M β) := integrable_finsetSum _ (hi q)
  rw [integral_const_mul, integral_finsetSum _ hi1]
  congr 1
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [integral_finsetSum _ (hi q)]
  rfl

/-- The face of the integer lattice under a face of the cube displaced by `x`. -/
def cubeFace (x : SiteZ4) (p : CubeFace4D) : Face := (offset p + x, p.1.2)

omit [NeZero M] in
theorem tile_face (z : S) (x : SiteZ4) (p : CubeFace4D) :
    tile (atSite z x) p = liftFace z (cubeFace x p) := by
  rw [tile_at]
  rfl

theorem cubeFace_mem {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) (p : CubeFace4D) :
    (cubeFace x p).1 ∈ boxZ4 (2 * d) := by
  apply (mem_boxZ4_iff _ _).mpr
  exact (norm_add _ _).trans ((Nat.add_le_add_right (offset_bound p) _).trans (by omega))

/-- The kernel of three cubes: `-(48³)⁻¹` times the sum over the faces of the three cubes of
    the free triangles. -/
def tripleKernel (x₁ x₂ x₃ : SiteZ4) : ℝ :=
  (-(48 ^ 3 : ℝ)⁻¹) * ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ u : CubeFace4D,
    tri (cubeFace x₁ q) (cubeFace x₂ p) (cubeFace x₃ u)

/-- The kernel of one face and two cubes. -/
def planeKernel (a : Face) (x₂ x₃ : SiteZ4) : ℝ :=
  (-(48 ^ 2 : ℝ)⁻¹) * ∑ q : CubeFace4D, ∑ u : CubeFace4D,
    tri a (cubeFace x₂ q) (cubeFace x₃ u)

/-- **The law of three cubes.** `β³` times the third cumulant of the cube fields at `z + x₁`,
    `z + x₂`, `z + x₃` is within `tripleCost / 8` of the kernel of three cubes. -/
theorem cube_triple (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁) (hr : 2 * d + 2 * K + 1 < r) (hr₁ : 2 * d + 2 * K₁ + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (ht₁ : 32 * (lineLength K₁ : ℝ) ^ 3 ≤ β)
    (z : S) {x₁ x₂ x₃ : SiteZ4} (h₁ : infNormZ4 x₁ + 1 ≤ 2 * d)
    (h₂ : infNormZ4 x₂ + 1 ≤ 2 * d) (h₃ : infNormZ4 x₃ + 1 ≤ 2 * d) :
    |β ^ 3 * wCum3 χ β N (plaqCubeCellField χ (atSite z x₁))
        (plaqCubeCellField χ (atSite z x₂)) (plaqCubeCellField χ (atSite z x₃)) -
      tripleKernel x₁ x₂ x₃| ≤ tripleCost β r K K₁ / 8 := by
  let f (q p u : CubeFace4D) :=
    third β (tile (atSite z x₁) q) (tile (atSite z x₂) p) (tile (atSite z x₃) u) -
      tri (cubeFace x₁ q) (cubeFace x₂ p) (cubeFace x₃ u)
  have hf (q p u : CubeFace4D) : |f q p u| ≤ tripleCost β r K K₁ := by
    simp only [f, tile_face]
    exact free_triple he hm hb hM hK hK₁ hr hr₁ ht ht₁ z (cubeFace_mem h₁ q)
      (cubeFace_mem h₂ p) (cubeFace_mem h₃ u)
  have e : β ^ 3 * wCum3 χ β N (plaqCubeCellField χ (atSite z x₁))
        (plaqCubeCellField χ (atSite z x₂)) (plaqCubeCellField χ (atSite z x₃)) -
      tripleKernel x₁ x₂ x₃ = (-(48 ^ 3 : ℝ)⁻¹) * ∑ q, ∑ p, ∑ u, f q p u := by
    rw [cube_third]
    simp only [f, tripleKernel, Finset.sum_sub_distrib, mul_sub]
  have hs : |∑ q, ∑ p, ∑ u, f q p u| ≤ 24 * (24 * (24 * tripleCost β r K K₁)) := by
    have h3 (q p : CubeFace4D) : |∑ u, f q p u| ≤ 24 * tripleCost β r K K₁ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun u _ ↦ hf q p u).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
      norm_num
    have h2 (q : CubeFace4D) : |∑ p, ∑ u, f q p u| ≤ 24 * (24 * tripleCost β r K K₁) := by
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
  rw [abs_neg, abs_of_pos (by positivity)]
  ring

/-- **The law of one plaquette and two cubes.** `β³` times the third cumulant of the trace of
    the face `a` of the chart of `z` and the cube fields at `z + x₂`, `z + x₃` is within
    `tripleCost / 4` of the kernel of one face and two cubes. -/
theorem face_cube_cube (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁) (hr : 2 * d + 2 * K + 1 < r) (hr₁ : 2 * d + 2 * K₁ + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (ht₁ : 32 * (lineLength K₁ : ℝ) ^ 3 ≤ β)
    (z : S) {a : Face} (ha : a.1 ∈ boxZ4 (2 * d)) {x₂ x₃ : SiteZ4}
    (h₂ : infNormZ4 x₂ + 1 ≤ 2 * d) (h₃ : infNormZ4 x₃ + 1 ≤ 2 * d) :
    |β ^ 3 * wCum3 χ β N (face (liftFace z a)) (plaqCubeCellField χ (atSite z x₂))
        (plaqCubeCellField χ (atSite z x₃)) - planeKernel a x₂ x₃| ≤
      tripleCost β r K K₁ / 4 := by
  let f (q u : CubeFace4D) :=
    third β (liftFace z a) (tile (atSite z x₂) q) (tile (atSite z x₃) u) -
      tri a (cubeFace x₂ q) (cubeFace x₃ u)
  have hf (q u : CubeFace4D) : |f q u| ≤ tripleCost β r K K₁ := by
    simp only [f, tile_face]
    exact free_triple he hm hb hM hK hK₁ hr hr₁ ht ht₁ z ha (cubeFace_mem h₂ q)
      (cubeFace_mem h₃ u)
  have e : β ^ 3 * wCum3 χ β N (face (liftFace z a)) (plaqCubeCellField χ (atSite z x₂))
        (plaqCubeCellField χ (atSite z x₃)) - planeKernel a x₂ x₃ =
      (-(48 ^ 2 : ℝ)⁻¹) * ∑ q, ∑ u, f q u := by
    rw [face_cube_cube_third]
    simp only [f, planeKernel, Finset.sum_sub_distrib, mul_sub]
  have hs : |∑ q, ∑ u, f q u| ≤ 24 * (24 * tripleCost β r K K₁) := by
    have h3 (q : CubeFace4D) : |∑ u, f q u| ≤ 24 * tripleCost β r K K₁ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun u _ ↦ hf q u).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
      norm_num
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun q _ ↦ h3 q).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
    norm_num
  rw [e, abs_mul]
  refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq ?_
  rw [abs_neg, abs_of_pos (by positivity)]
  ring

/-! ## Section 4. The scale of the error on the power window -/

/-- The inner radius of the window of the scale `T`. -/
def innerRadius (T : ℕ) := T ^ 7

theorem outerS (hT : 1 ≤ T) : Scale T 36 (outer T) 1 := by
  have h := (Scale.radius hT).pow 36
  rw [one_pow, one_mul] at h
  rw [outer, Nat.cast_pow]
  exact h

theorem widthS (hT : 1 ≤ T) : Scale T 36 (width (reach T)) 16 := by
  have h := (((outerS hT).left 6 (by norm_num)).left 2 (by norm_num)).add
    ((Scale.fixed hT (show (0 : ℝ) ≤ 4 by norm_num)).up 36 (by decide))
  unfold width reach
  push_cast
  rw [show (16 : ℝ) = 2 * (6 * 1) + 4 by norm_num]
  exact h

theorem lenS (hT : 1 ≤ T) :
    Scale T 36 (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width (reach T)))
      (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length 16) := by
  unfold TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length
  push_cast
  exact ((widthS hT).left 4 (by norm_num)).add ((Scale.fixed hT zero_le_one).up 36 (by decide))

theorem fluxLenS (hT : 1 ≤ T) :
    Scale T 36 (lengthBound (width (reach T))) (lengthBound 16) := by
  unfold lengthBound
  push_cast
  exact ((widthS hT).left 8 (by norm_num)).add
    ((Scale.fixed hT (show (0 : ℝ) ≤ 5 by norm_num)).up 36 (by decide))

theorem fluxS (hT : 1 ≤ T) : Scale T 72 (fluxBound (width (reach T))) (fluxBound 16) :=
  (((fluxLenS hT).pow 2).left 9216 (by norm_num)).mul (Scale.fixed hT thirdBound_nn)

theorem divS (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-228) (divCost β (width (reach T))) (divCost 1 16) := by
  have h := Scale.inv hT hb
  have h₁ := ((fluxS hT).left 2 (by norm_num)).mul h
  have h₂ := ((h.pow 2).left (128 / Real.exp 1 ^ 2) (by positivity)).up (-228) (by decide)
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  rw [show divCost β (width (reach T)) = 2 * fluxBound (width (reach T)) * β⁻¹ +
        128 / Real.exp 1 ^ 2 * (β⁻¹) ^ 2 by unfold divCost; field_simp,
      show divCost 1 16 = 2 * fluxBound 16 * 1 + 128 / Real.exp 1 ^ 2 * 1 ^ 2 by
        unfold divCost; ring]
  exact h₁.add h₂

theorem cycleS (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-228) (cycleCost β (width (reach T))) (cycleCost 1 16) := by
  have h : Scale T 72 (bianchiCost (width (reach T))) (bianchiCost 16) :=
    ((Scale.fixed hT (show (0 : ℝ) ≤ 1440 by norm_num)).up 72 (by decide)).add
      ((((lenS hT).pow 2).left 16 (by norm_num)).left 596 (by norm_num))
  unfold cycleCost
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_one]
  exact (((h.left 4 (by norm_num)).mul (Scale.fixed hT thirdBound_nn)).mul (Scale.inv hT hb))

theorem productPrice_nn : 0 ≤ productPrice := by
  unfold productPrice secondPrice
  positivity

theorem secondPrice_nn : 0 ≤ secondPrice := by
  unfold secondPrice
  positivity

theorem fluxOverS (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-228) (fluxBound (width (reach T)) / β) (fluxBound 16 / 1) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_one]
  exact (fluxS hT).mul (Scale.inv hT hb)

theorem changeOverS (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-228) (changePrice (width (reach T)) / β) (changePrice 16 / 1) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_one]
  exact ((((fluxLenS hT).pow 2).left 256 (by norm_num)).mul
    (Scale.fixed hT thirdBound_nn)).mul (Scale.inv hT hb)

theorem invSqS (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) {c : ℝ} (hc : 0 ≤ c) :
    Scale T (-228) (c / β ^ 2) (c / 1 ^ 2) := by
  simp only [div_eq_mul_inv, ← inv_pow, inv_one]
  exact (((Scale.inv hT hb).pow 2).left _ hc).up _ (by decide)

theorem divPriceS (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-228) (divPrice β (width (reach T))) (divPrice 1 16) := by
  have hq := div_nonneg productPrice_nn (show (0 : ℝ) ≤ 4 by norm_num)
  exact (((((fluxOverS hT hb).left _ mark_nn).add
    (invSqS hT hb (mul_nonneg mark_nn secondPrice_nn))).add (changeOverS hT hb)).add
      ((divS hT hb).left _ hq)).left 4 (by norm_num)

theorem row2S (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) {C C₀ : ℝ} (hC : Scale T (-36) C C₀) :
    Scale T (-36) (rowPrice2 β (width (reach T)) C C) (rowPrice2 1 16 C₀ C₀) := by
  have hq := div_nonneg productPrice_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have t1 := ((fluxOverS hT hb).left _ markFourth_nonneg).up (-36) (by decide)
  have t2 := (invSqS hT hb (mul_nonneg markFourth_nonneg secondPrice_nn)).up (-36) (by decide)
  have t4 := ((changeOverS hT hb).left _ mark_nn).up (-36) (by decide)
  have t7 := ((divS hT hb).left _ markFourth_nonneg).up (-36) (by decide)
  have t8 := ((divPriceS hT hb).left _ hq).up (-36) (by decide)
  have t9 := (((divS hT hb).left _ hq).left _ hq).up (-36) (by decide)
  exact ((((((((((t1.add t2).add hC).add t4).add hC).add t4).add t7).add t8).add t9).add
    t8).add t9).left 16 (by norm_num)

theorem cyc2S (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-36) (cycPrice2 β (width (reach T))) (cycPrice2 1 16) := by
  have hq := div_nonneg productPrice_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have k := cycleS hT hb
  have a := (k.left _ markFourth_nonneg).up (-36) (by decide)
  have b := ((k.left _ mark_nn).left _ hq).up (-36) (by decide)
  exact (((a.add a).add b).add b).left 4 (by norm_num)

theorem innerS (hT : 1 ≤ T) : Scale T 7 (innerRadius T) 1 := by
  have h := (Scale.radius hT).pow 7
  rw [one_pow, one_mul] at h
  rw [innerRadius, Nat.cast_pow]
  exact h

theorem innerInvS (hT : 1 ≤ T) : Scale T (-7) (innerRadius T : ℝ)⁻¹ 1 := by
  refine ⟨by exact_mod_cast hT, by positivity, zero_le_one, ?_⟩
  rw [one_mul, zpow_neg, zpow_ofNat, innerRadius, Nat.cast_pow]

theorem smooth2S (hT : 1 ≤ T) {x c : ℝ} (h : Scale T (-36) x c) :
    Scale T (-7) (smoothingCost (innerRadius T) x) (smoothingCost 1 c) := by
  unfold smoothingCost
  rw [Nat.cast_one]
  exact (((((innerS hT).pow 2).div 2 (by norm_num)).pow 2).mul h).up _ (by decide)

theorem tailConstant2_nn : 0 ≤ tailConstant2 := by
  have h₁ := productPrice_nn
  have h₂ := mark_nn
  have h₃ := markFourth_nonneg
  unfold tailConstant2 mixConstant
  positivity

theorem contact2S (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) {C C₀ : ℝ}
    (hC : Scale T (-36) C C₀) :
    Scale T (-7) (contactPrice2 β (reach T) (innerRadius T) C C)
      (contactPrice2 1 6 1 C₀ C₀) := by
  have hx := ((row2S hT hb hC).left 32 (by norm_num)).add
    ((cyc2S hT hb).left 128 (by norm_num))
  unfold contactPrice2
  rw [Nat.cast_one, div_eq_mul_inv, div_eq_mul_inv, inv_one]
  exact (((innerInvS hT).left _ tailConstant2_nn).add (smooth2S hT hx)).left 2 (by norm_num)

theorem wick3S (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-6) (wickError3 β (reach T) (innerRadius T) (outer T)) (wickError3 1 6 1 1) := by
  have hq := div_nonneg productPrice_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have hC := contact_scale hT hb
  have hf : Scale T (-36) (fourthPrice β) (fourthPrice 1) := by
    unfold fourthPrice
    rw [div_eq_mul_inv _ (β ^ 2), div_eq_mul_inv _ ((1 : ℝ) ^ 2), ← inv_pow, ← inv_pow,
      inv_one]
    exact (((Scale.inv hT hb).pow 2).left _ (by positivity)).up _ (by decide)
  have a := ((contact2S hT hb hC).left 3 (by norm_num)).up (-6) (by decide)
  have b := ((hC.left _ hq).left 6 (by norm_num)).up (-6) (by decide)
  have c := ((hf.left _ markFourth_nonneg).left 2 (by norm_num)).up (-6) (by decide)
  exact (a.add b).add c

theorem tripleS (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    Scale T (-3) (tripleCost β (reach T) (innerRadius T) (outer T)) (tripleCost 1 6 1 1) :=
  (Scale.root (e := -3) (wick3S hT hb)).add
    (((((Scale.root (e := -18) (free_scale hT hb)).mul
      (Scale.fixed hT (show 0 ≤ Real.sqrt productPrice ^ 2 + 2 * Real.sqrt productPrice + 4
        by positivity))).up (-3) (by decide)).left 3 (by norm_num)).div 8 (by norm_num))

/-- **The scale of the error.** On the window `β ≥ T³⁰⁰` with the radii `T⁷` and `T³⁶`,
    `T³` times the error of the free triangle is at most its value at the unit sizes. -/
theorem triple_scale (hT : 1 ≤ T) (hb : (T : ℝ) ^ 300 ≤ β) :
    (T : ℝ) ^ 3 * tripleCost β (reach T) (innerRadius T) (outer T) ≤ tripleCost 1 6 1 1 := by
  have hh := (tripleS hT hb).bound
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at hh
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hh)

omit [NeZero M] in
/-- The sizes of the chart of the scale `T` with its two radii. -/
theorem triple_sizes (hT : 2 ≤ T) (hM : 16 * T ^ 36 ≤ M) (hb : (T : ℝ) ^ 300 ≤ β) :
    width (reach T) ≤ M ∧ 1 ≤ innerRadius T ∧ 1 ≤ outer T ∧
      2 * (4 * T) + 2 * innerRadius T + 1 < reach T ∧
      2 * (4 * T) + 2 * outer T + 1 < reach T ∧
      32 * (lineLength (innerRadius T) : ℝ) ^ 3 ≤ β ∧
      32 * (lineLength (outer T) : ℝ) ^ 3 ≤ β := by
  obtain ⟨hw, hk, hr, hc⟩ := chart_sizes hT hM hb
  have hio : innerRadius T ≤ outer T :=
    Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 7 ≤ 36)
  have h1 : 1 ≤ innerRadius T := (show 1 ≤ T ^ 7 from Nat.one_le_pow _ _ (by omega))
  have hl : (lineLength (innerRadius T) : ℝ) ≤ lineLength (outer T) := by
    unfold lineLength
    exact_mod_cast (by omega : 4 * innerRadius T + 1 ≤ 4 * outer T + 1)
  have hc' : 32 * (lineLength (innerRadius T) : ℝ) ^ 3 ≤ β :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 3)
      (by norm_num)).trans hc
  exact ⟨hw, h1, hk, by omega, hr, hc', hc⟩

/-! ## Section 5. The two laws on the power window -/

/-- **The law of three cubes on the power window.** For `T ≥ 2`, an even side
    `M ≥ 16 T³⁶` and `β ≥ T³⁰⁰`: at all displacements of sup norm below `8 T`, `β³` times the
    third cumulant of the three cube fields is within `tripleCost 1 6 1 1 / (8 T³)` of the
    kernel of three cubes. -/
theorem all_triples (he : M = 2 * m) (hm : 2 ≤ m) (hT : 2 ≤ T)
    (hM : 16 * T ^ 36 ≤ M) (hb : (T : ℝ) ^ 300 ≤ β) (z : S)
    {x₁ x₂ x₃ : SiteZ4} (h₁ : infNormZ4 x₁ + 1 ≤ 8 * T) (h₂ : infNormZ4 x₂ + 1 ≤ 8 * T)
    (h₃ : infNormZ4 x₃ + 1 ≤ 8 * T) :
    (T : ℝ) ^ 3 * |β ^ 3 * wCum3 χ β N (plaqCubeCellField χ (atSite z x₁))
        (plaqCubeCellField χ (atSite z x₂)) (plaqCubeCellField χ (atSite z x₃)) -
      tripleKernel x₁ x₂ x₃| ≤ tripleCost 1 6 1 1 / 8 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw, hk, hk₁, hr, hr₁, hc, hc₁⟩ := triple_sizes hT hM hb
  have h := cube_triple he hm hp hw hk hk₁ hr hr₁ hc hc₁ z (x₁ := x₁) (x₂ := x₂) (x₃ := x₃)
    (by omega) (by omega) (by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (T : ℝ) ^ 3)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (triple_scale (by omega) hb) (by norm_num)

/-- **The law of one plaquette and two cubes on the power window.** Under the same
    conditions, for a face `a` of the chart of `z` in the box of radius `8 T`. -/
theorem all_face_cube_cube (he : M = 2 * m) (hm : 2 ≤ m) (hT : 2 ≤ T)
    (hM : 16 * T ^ 36 ≤ M) (hb : (T : ℝ) ^ 300 ≤ β) (z : S)
    {a : Face} (ha : a.1 ∈ boxZ4 (2 * (4 * T))) {x₂ x₃ : SiteZ4}
    (h₂ : infNormZ4 x₂ + 1 ≤ 8 * T) (h₃ : infNormZ4 x₃ + 1 ≤ 8 * T) :
    (T : ℝ) ^ 3 * |β ^ 3 * wCum3 χ β N (face (liftFace z a))
        (plaqCubeCellField χ (atSite z x₂)) (plaqCubeCellField χ (atSite z x₃)) -
      planeKernel a x₂ x₃| ≤ tripleCost 1 6 1 1 / 4 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw, hk, hk₁, hr, hr₁, hc, hc₁⟩ := triple_sizes hT hM hb
  have h := face_cube_cube he hm hp hw hk hk₁ hr hr₁ hc hc₁ z ha (x₂ := x₂) (x₃ := x₃)
    (by omega) (by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (T : ℝ) ^ 3)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (triple_scale (by omega) hb) (by norm_num)

end

end Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D
