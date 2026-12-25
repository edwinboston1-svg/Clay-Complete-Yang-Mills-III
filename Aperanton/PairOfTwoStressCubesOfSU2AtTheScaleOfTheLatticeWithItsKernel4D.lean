/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
import Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D

/-!
# The pair of two stress cubes of SU(2) at the scale of the lattice, with its kernel

Namespace `Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D`.

## What it binds

Wilson's law of SU(2) on an even torus through `ymExpect4D`, the covariance `wCov` of two
functions (root 2212), the component `0 0` of the lattice stress field `plaqStressTensorField`
and its form in faces (`stress_eq_faces`, root 2451), the pair law of two faces of one chart
(`pair_entry`, root 1788) with its scale on the power window (`pair_scale`, root 1800), the
entries of the lattice projection and their limit numerators (root 2350).

## What it holds

1. THE FIELD OF A CUBE WITH A WEIGHT ON THE PLANES (`weightedCube`, `continuous_weightedCube`,
   `stress_eq_weightedCube`, `weightedCube_mean`, `weightedCube_source`). `weightedCube σ z` is
   `1 / 16` of the sum over the twenty-four faces of the cube at `z` of the trace of the face
   times the weight `σ` of its plane. The stress field `T₀₀` of the cube is `weightedCube sg0`.
   `β` times the centred field is `-(1 / 16)` times the sum of the marks of the faces with the
   weights.
2. THE COVARIANCE OF TWO SUCH FIELDS IN FACES (`wCov_centred`, `plane_pair_sum`). The covariance
   of two continuous functions is the mean of the product of the centred functions, and
   `β² wCov (weightedCube σ z) (weightedCube τ y)` is `1 / 256` of the sum over the faces of
   the two cubes of the product of the weights times the covariance of the marks.
3. THE LAW OF TWO WEIGHTED CUBES (`planePairKernel`, `plane_pair`, `all_plane_pairs`). For
   weights of size at most `1`, in one chart: `β²` times the covariance of the fields at `z` and
   `z + x` is within `9 / 4 · cubePairCost` of `planePairKernel σ τ x`, `3 / 512` of the sum
   over the faces of the product of the weights times the square of the entry of the lattice
   projection. On the power window (`t ≥ 2`, an even side `M ≥ 16 t³⁶`, `β ≥ t³⁰⁰`,
   displacements of sup norm below `8 t`) the error is at most `9 / 4 · cubePairCost 1 6 1 / t¹⁸`.
4. THE KERNEL (`abs_planePairKernel_le`, `planePairKernel_third`, `angSum`,
   `sum_weight_pim_sq`, `tendsto_planePairKernel`). At every displacement
   `|planePairKernel σ τ x| ≤ 9 pairKernel x`. With the weight `1 / 3` on every plane the
   kernel is `pairKernel` of root 1788. Along the cofinite filter of `ℤ⁴`,
   `|x|⁸ planePairKernel σ τ x - (3 / 32) angSum σ τ x / (4 π² |x|²)²` tends to `0`, `angSum`
   the sum over the pairs of planes of the product of the weights times the square of the limit
   numerator.
5. THE ANGULAR SUMS OF THE STRESS FIELD (`sum_sg0_pnum_sq`, `sum_one_sg0_pnum_sq`,
   `stressLimit`, `tendsto_stressPairKernel`, `stressLimit_ax`, `stress_angle_bounds`,
   `stress_angle_cone`, `stressLimit_bounds`, `stressLimit_cone`). With the sign of the stress
   field on both planes the angular sum is `32 (3 Q² - 16 x₀² Q + 16 x₀⁴)`, `Q = |x|²`; with
   the sign on one plane only it is `0` in every direction. So `|x|⁸` times the kernel of two
   stress cubes tends to `stressLimit x = 3 (3 Q² - 16 x₀² Q + 16 x₀⁴) / (16 π⁴ Q²)`: on the
   axis `9 / (16 π⁴)`, between `-3 / (16 π⁴)` and `9 / (16 π⁴)` in every direction, and at
   least `6 / (16 π⁴)` in the cone `15 Q ≤ 16 x₀²`.
6. THE LAW OF TWO STRESS CUBES OF SU(2) AT THE SCALE OF THE LATTICE (`su2_stress_pair_law`,
   `su2_stress_pair_abs`, `su2_stress_pair_cone`). For every `ε > 0` there is `T₀` such that
   for `t ≥ T₀`, an even side `M ≥ 16 t³⁶`, `β ≥ t³⁰⁰`, every site `z` and every displacement
   `x` with `t ≤ |x|_∞ ≤ 8 t - 1`:
   `| |x|⁸ β² wCov (T₀₀ z) (T₀₀ (z + x)) - stressLimit x | ≤ ε`. With `ε = 1 / (16 π⁴)`: the
   size of `|x|⁸ β² wCov` is at most `10 / (16 π⁴)` at every such displacement, and it is at
   least `5 / (16 π⁴)` in the cone.

## The constants at the values their hypotheses force

`9 / (16 π⁴)` is about `5.77 · 10⁻³`, nine times the constant `1 / (16 π⁴)` of the pair of two
cube fields (root 2354); `6 / (16 π⁴)` is about `3.85 · 10⁻³`, `-3 / (16 π⁴)` about
`-1.92 · 10⁻³`. The limit is zero on the two cones `x₀² = Q / 4` and `x₀² = 3 Q / 4` and negative
between them, with the least value at `x₀² = Q / 2`. The cone `15 Q ≤ 16 x₀²` is the set of the
displacements whose part across the axis is at most `1 / √15` of the part along it, a half
opening of about `14.5` degrees. The error `9 / 4 · cubePairCost 1 6 1 / t¹⁸` stands against a
kernel of the order `t⁻⁸`: a relative error of the order `t⁻¹⁰`, as for the cube pair.

## The controls

`planePairKernel_third`: with the weight `1 / 3` the kernel is the kernel of the cube pair, the
known answer of root 1788. `sum_one_sg0_pnum_sq`: with the sign of the stress field on one
plane only the angular sum is zero, so the leading term of the pair of a cube field and a stress
cube vanishes in every direction; the sign on both planes gives a nonzero sum. `stressLimit_ax`:
on the axis the limit is the number `9 / (16 π⁴)` that the diagonal limit numerators `-4`, `4`
give by hand (six planes, sixteen pairs of faces each, `16` the square of the numerator,
`3 / 512 · 16 · 6 · 16 = 9`). The hypothesis `t ≤ |x|_∞` cannot be dropped in 6: at `x = 0` the
covariance is a variance and `|x|⁸` is `0`.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`exists_fourPointClause_of_stress_excess`, root 2451;
`StressExcessAtLargeRungs`, root 2489): its number `⟨D, D⟩`, the reflected pairing of the smeared
stress field with itself, is a double sum of the pair of two stress cubes. 6 holds that pair for
Wilson's weight at the scale of the lattice with its constant and its sign; 3 holds it for every
weight of the planes, the form in which the pair of two fields of a level is read plane by
plane.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D

noncomputable section

/-! ## Section 1. Three rules of finite sums and two bounds of a polynomial -/

section Rules

/-- A constant times the difference of two signed sums, when each centred term is the opposite
    of a mark. -/
theorem signed_centre {ι : Type*} (t : Finset ι) (c b : ℝ) (σ W m k : ι → ℝ)
    (h : ∀ i, b * (W i - m i) = -k i) :
    b * (c * ∑ i ∈ t, σ i * W i - c * ∑ i ∈ t, σ i * m i) = -c * ∑ i ∈ t, σ i * k i := by
  have e : ∑ i ∈ t, σ i * k i = -(b * (∑ i ∈ t, σ i * W i - ∑ i ∈ t, σ i * m i)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := h i
    linear_combination (σ i) * hi
  rw [e]
  ring

/-- The product of two signed sums with the same constant. -/
theorem signed_product {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ℝ) (σ a : ι → ℝ)
    (τ b : κ → ℝ) :
    (-c * ∑ i ∈ s, σ i * a i) * (-c * ∑ j ∈ t, τ j * b j) =
      c ^ 2 * ∑ i ∈ s, ∑ j ∈ t, σ i * τ j * (a i * b j) := by
  have e : ∑ i ∈ s, ∑ j ∈ t, σ i * τ j * (a i * b j) =
      (∑ i ∈ s, σ i * a i) * ∑ j ∈ t, τ j * b j := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e]
  ring

/-- A weighted double sum less three halves of another, term by term. -/
theorem signed_double_sub {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ℝ)
    (w A E : ι → κ → ℝ) :
    c * ∑ i ∈ s, ∑ j ∈ t, w i j * A i j - 3 / 2 * c * ∑ i ∈ s, ∑ j ∈ t, w i j * E i j =
      c * ∑ i ∈ s, ∑ j ∈ t, w i j * (A i j - 3 / 2 * E i j) := by
  have h : ∑ i ∈ s, ∑ j ∈ t, w i j * (A i j - 3 / 2 * E i j) =
      ∑ i ∈ s, ∑ j ∈ t, w i j * A i j - 3 / 2 * ∑ i ∈ s, ∑ j ∈ t, w i j * E i j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]
  ring

/-- The angular polynomial of two stress fields lies between `-Q²` and `3 Q²`. -/
theorem stress_angle_bounds {Q w : ℝ} (hw : w ^ 2 ≤ Q) :
    -(Q ^ 2) ≤ 3 * Q ^ 2 - 16 * w ^ 2 * Q + 16 * w ^ 4 ∧
      3 * Q ^ 2 - 16 * w ^ 2 * Q + 16 * w ^ 4 ≤ 3 * Q ^ 2 := by
  constructor
  · nlinarith [sq_nonneg (Q - 2 * w ^ 2)]
  · nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw)]

/-- In the cone `15 Q ≤ 16 w²` the angular polynomial of two stress fields is at least
    `2 Q²`. -/
theorem stress_angle_cone {Q w : ℝ} (hQ : 0 ≤ Q) (hc : 15 * Q ≤ 16 * w ^ 2) :
    2 * Q ^ 2 ≤ 3 * Q ^ 2 - 16 * w ^ 2 * Q + 16 * w ^ 4 := by
  have h1 : Q ≤ 16 * w ^ 2 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h1), sq_nonneg Q]

end Rules

/-! ## Section 2. The field of a cube with a weight on the planes, under Wilson's law -/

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
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D
  (entry pairKernel cubePairCost pair_entry)
open Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D (pair_scale)
open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D (face_source)
open Aperanton.GaugeCurvatureDualAndStress4D (plaqStressTensorField)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (sg0 abs_sg0 stress_eq_faces)

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "S" => Site4D N
variable {β : ℝ} {m : ℕ}

/-- **The field of a cube with a weight on the planes**: `1 / 16` of the sum over the
    twenty-four faces of the cube of the trace of the face times the weight of its plane. -/
def weightedCube (σ : Plane → ℝ) (z : S) (U : Ω) : ℝ :=
  (16 : ℝ)⁻¹ * ∑ p : CubeFace4D, σ p.1.2 * face (tile z p) U

omit [NeZero M] in
theorem continuous_weightedCube (σ : Plane → ℝ) (z : S) :
    Continuous (weightedCube σ z : Ω → ℝ) := by
  change Continuous (fun U : Ω ↦ (16 : ℝ)⁻¹ * ∑ p : CubeFace4D, σ p.1.2 * face (tile z p) U)
  exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    continuous_const.mul (face_cont (tile z p)))

omit [NeZero M] in
/-- The component `0 0` of the stress field of a cube of SU(2) is the field of the cube with
    the sign `sg0` on the planes. -/
theorem stress_eq_weightedCube (z : S) :
    (plaqStressTensorField χ 0 0 z : Ω → ℝ) = weightedCube sg0 z :=
  funext fun U ↦ stress_eq_faces z U

/-- The mean of the field of a cube with a weight on the planes. -/
theorem weightedCube_mean (β : ℝ) (σ : Plane → ℝ) (z : S) :
    mean β (weightedCube σ z) =
      (16 : ℝ)⁻¹ * ∑ p : CubeFace4D, σ p.1.2 * mean β (face (tile z p)) := by
  unfold mean weightedCube
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦
    (integrable β (face_cont (tile z p))).const_mul (σ p.1.2)]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _

/-- `β` times the centred field of a cube with a weight on the planes is `-(1 / 16)` times the
    sum of the marks of its faces with the weights. -/
theorem weightedCube_source (β : ℝ) (σ : Plane → ℝ) (z : S) (U : Ω) :
    β * (weightedCube σ z U - mean β (weightedCube σ z)) =
      -(16 : ℝ)⁻¹ * ∑ p : CubeFace4D, σ p.1.2 * mark β (tile z p) U := by
  rw [weightedCube_mean]
  exact signed_centre Finset.univ (16 : ℝ)⁻¹ β (fun p : CubeFace4D ↦ σ p.1.2)
    (fun p ↦ face (tile z p) U) (fun p ↦ mean β (face (tile z p)))
    (fun p ↦ mark β (tile z p) U) (fun p ↦ face_source β (tile z p) U)

/-- The covariance of two continuous functions under Wilson's law is the mean of the product
    of the two centred functions. -/
theorem wCov_centred {X Y : Ω → ℝ} (hX : Continuous X) (hY : Continuous Y) :
    wCov χ β N X Y = ∫ U, (X U - mean β X) * (Y U - mean β Y) ∂law M β := by
  have h (U : Ω) : (X U - mean β X) * (Y U - mean β Y) =
      (X U * Y U - X U * mean β Y) - mean β X * (Y U - mean β Y) := by ring
  have hXY : Continuous (fun U : Ω ↦ X U * Y U) := hX.mul hY
  have hi : Integrable (fun U ↦ X U * Y U) (law M β) := integrable β hXY
  have hx := integrable β hX
  have hy := integrable β hY
  simp_rw [h]
  have hxy : Integrable (fun U ↦ X U * Y U - X U * mean β Y) (law M β) :=
    hi.sub (hx.mul_const _)
  have hy' : Integrable (fun U ↦ mean β X * (Y U - mean β Y)) (law M β) :=
    (show Integrable (fun U ↦ Y U - mean β Y) (law M β) from
      hy.sub (integrable_const _)).const_mul _
  rw [integral_sub hxy hy', integral_sub hi (hx.mul_const _), integral_mul_const,
    integral_const_mul, integral_sub hy (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul, mean, sub_self, mul_zero, sub_zero]
  rw [full β hXY, full β hX, full β hY]
  rfl

/-- **The covariance of two weighted cubes in faces**: `β²` times the covariance of the fields
    of two cubes with weights on the planes is `1 / 256` of the sum over the faces of the two
    cubes of the product of the weights times the covariance of the marks. -/
theorem plane_pair_sum (β : ℝ) (σ τ : Plane → ℝ) (z y : S) :
    β ^ 2 * wCov χ β N (weightedCube σ z) (weightedCube τ y) =
      (256 : ℝ)⁻¹ * ∑ q : CubeFace4D, ∑ p : CubeFace4D,
        σ q.1.2 * τ p.1.2 * covariance β (tile y p) (tile z q) := by
  rw [wCov_centred (continuous_weightedCube σ z) (continuous_weightedCube τ y),
    ← integral_const_mul]
  have hi (q p : CubeFace4D) :
      Integrable (fun U : Ω ↦ mark β (tile z q) U * mark β (tile y p) U) (law M β) :=
    integrable β ((mark_cont β _).mul (mark_cont β _))
  have hh (U : Ω) : β ^ 2 * ((weightedCube σ z U - mean β (weightedCube σ z)) *
      (weightedCube τ y U - mean β (weightedCube τ y))) =
      (256 : ℝ)⁻¹ * ∑ q : CubeFace4D, ∑ p : CubeFace4D,
        σ q.1.2 * τ p.1.2 * (mark β (tile z q) U * mark β (tile y p) U) := by
    have e : β ^ 2 * ((weightedCube σ z U - mean β (weightedCube σ z)) *
        (weightedCube τ y U - mean β (weightedCube τ y))) =
        (β * (weightedCube σ z U - mean β (weightedCube σ z))) *
          (β * (weightedCube τ y U - mean β (weightedCube τ y))) := by ring
    rw [e, weightedCube_source β σ z U, weightedCube_source β τ y U]
    have h := signed_product Finset.univ Finset.univ (16 : ℝ)⁻¹
      (fun q : CubeFace4D ↦ σ q.1.2) (fun q ↦ mark β (tile z q) U)
      (fun p : CubeFace4D ↦ τ p.1.2) (fun p ↦ mark β (tile y p) U)
    rw [show ((16 : ℝ)⁻¹) ^ 2 = (256 : ℝ)⁻¹ by norm_num] at h
    exact h
  simp_rw [hh]
  rw [integral_const_mul, integral_finsetSum _ fun q _ ↦
    integrable_finsetSum _ fun p _ ↦ (hi q p).const_mul (σ q.1.2 * τ p.1.2)]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ fun p _ ↦ (hi q p).const_mul (σ q.1.2 * τ p.1.2)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul]
  rfl

/-- **The kernel of the pair of two cubes with weights on the planes**: `3 / 512` of the sum
    over the faces of the two cubes of the product of the weights times the square of the
    entry of the lattice projection. -/
def planePairKernel (σ τ : Plane → ℝ) (x : SiteZ4) : ℝ :=
  (3 / 512 : ℝ) * ∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * entry x q p ^ 2

variable {r K d : ℕ}

/-- **The law of two weighted cubes in one chart.** For weights of size at most `1`: `β²` times
    the covariance of the fields of the cubes at `z` and `z + x` is within
    `9 / 4 · cubePairCost` of the kernel. -/
theorem plane_pair {σ τ : Plane → ℝ} (hσ : ∀ a, |σ a| ≤ 1) (hτ : ∀ a, |τ a| ≤ 1)
    (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) :
    |β ^ 2 * wCov χ β N (weightedCube σ z) (weightedCube τ (atSite z x)) -
        planePairKernel σ τ x| ≤ 9 / 4 * cubePairCost β r K := by
  obtain ⟨f, hfd⟩ : ∃ f : CubeFace4D → CubeFace4D → ℝ, f = fun q p ↦
      covariance β (tile (atSite z x) p) (tile z q) - 3 / 2 * entry x q p ^ 2 := ⟨_, rfl⟩
  have hf : ∀ q p : CubeFace4D, |f q p| ≤ cubePairCost β r K := fun q p ↦ by
    rw [hfd]
    exact pair_entry he hm hb hM hK hr ht z hx q p
  have e : β ^ 2 * wCov χ β N (weightedCube σ z) (weightedCube τ (atSite z x)) -
      planePairKernel σ τ x =
      (256 : ℝ)⁻¹ * ∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * f q p := by
    rw [plane_pair_sum, hfd]
    unfold planePairKernel
    rw [show (3 / 512 : ℝ) = 3 / 2 * (256 : ℝ)⁻¹ by norm_num]
    exact signed_double_sub Finset.univ Finset.univ (256 : ℝ)⁻¹
      (fun q p : CubeFace4D ↦ σ q.1.2 * τ p.1.2)
      (fun q p ↦ covariance β (tile (atSite z x) p) (tile z q)) (fun q p ↦ entry x q p ^ 2)
  have h1 : ∀ q p : CubeFace4D, |σ q.1.2 * τ p.1.2 * f q p| ≤ cubePairCost β r K :=
    fun q p ↦ by
      rw [abs_mul, abs_mul]
      calc |σ q.1.2| * |τ p.1.2| * |f q p| ≤ 1 * 1 * cubePairCost β r K :=
            mul_le_mul (mul_le_mul (hσ _) (hτ _) (abs_nonneg _) zero_le_one) (hf q p)
              (abs_nonneg _) (by norm_num)
        _ = cubePairCost β r K := by ring
  have hsum : |∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * f q p| ≤
      576 * cubePairCost β r K := by
    calc |∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * f q p|
        ≤ ∑ _q : CubeFace4D, ∑ _p : CubeFace4D, cubePairCost β r K :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ h1 q p))
      _ = 576 * cubePairCost β r K := by
          simp only [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul,
            Nat.cast_ofNat]
          ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (256 : ℝ)⁻¹)]
  calc (256 : ℝ)⁻¹ * |∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * f q p|
      ≤ (256 : ℝ)⁻¹ * (576 * cubePairCost β r K) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 9 / 4 * cubePairCost β r K := by ring

/-- **The law of two weighted cubes on the power window.** For weights of size at most `1`,
    `t ≥ 2`, an even side `M ≥ 16 t³⁶` and `β ≥ t³⁰⁰`: at all displacements of sup norm below
    `8 t` the error is at most `9 / 4 · cubePairCost 1 6 1 / t¹⁸`. -/
theorem all_plane_pairs {σ τ : Plane → ℝ} (hσ : ∀ a, |σ a| ≤ 1) (hτ : ∀ a, |τ a| ≤ 1)
    {t : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t) (hM : 16 * t ^ 36 ≤ M)
    (hb : (t : ℝ) ^ 300 ≤ β) (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 8 * t) :
    (t : ℝ) ^ 18 * |β ^ 2 * wCov χ β N (weightedCube σ z) (weightedCube τ (atSite z x)) -
        planePairKernel σ τ x| ≤ 9 / 4 * cubePairCost 1 6 1 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw, hk, hr, hc⟩ := chart_sizes ht hM hb
  have h := plane_pair hσ hτ he hm hp hw hk hr hc z (x := x) (by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 18)).trans ?_
  have hs := pair_scale (show 1 ≤ t by omega) hb
  calc (t : ℝ) ^ 18 * (9 / 4 * cubePairCost β (reach t) (outer t))
      = 9 / 4 * ((t : ℝ) ^ 18 * cubePairCost β (reach t) (outer t)) := by ring
    _ ≤ 9 / 4 * cubePairCost 1 6 1 := mul_le_mul_of_nonneg_left hs (by norm_num)

end Law

/-! ## Section 3. The kernel: its size, a known answer, and its limit -/

section Kernel

open Aperanton.ContinuumO4Restoration4D (CubeFace4D card_cubeFace4D)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (offset)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry pairKernel)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (sg0 abs_sg0 sg0_p01 sg0_p02 sg0_p03 sg0_p12 sg0_p13 sg0_p23)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax ax_zero normSq_ax)
open scoped Real

/-- At every displacement the kernel of two weighted cubes, with weights of size at most `1`,
    is at most nine times the kernel of the pair of two cube fields in size. -/
theorem abs_planePairKernel_le {σ τ : Plane → ℝ} (hσ : ∀ a, |σ a| ≤ 1)
    (hτ : ∀ a, |τ a| ≤ 1) (x : SiteZ4) :
    |planePairKernel σ τ x| ≤ 9 * pairKernel x := by
  have h : |∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * entry x q p ^ 2| ≤
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, entry x q p ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (entry x q p))]
        calc |σ q.1.2| * |τ p.1.2| * entry x q p ^ 2 ≤ 1 * 1 * entry x q p ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hσ _) (hτ _) (abs_nonneg _) zero_le_one) (sq_nonneg _)
          _ = entry x q p ^ 2 := by ring))
  unfold planePairKernel pairKernel
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 512)]
  calc (3 / 512 : ℝ) *
        |∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * entry x q p ^ 2|
      ≤ 3 / 512 * ∑ q : CubeFace4D, ∑ p : CubeFace4D, entry x q p ^ 2 :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 9 * (1 / 1536 * ∑ q : CubeFace4D, ∑ p : CubeFace4D, entry x q p ^ 2) := by ring

/-- A KNOWN ANSWER: with the weight `1 / 3` on every plane the kernel is the kernel of the pair
    of two cube fields. -/
theorem planePairKernel_third (x : SiteZ4) :
    planePairKernel (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) x = pairKernel x := by
  have e : ∑ q : CubeFace4D, ∑ p : CubeFace4D, (1 / 3 : ℝ) * (1 / 3) * entry x q p ^ 2 =
      1 / 9 * ∑ q : CubeFace4D, ∑ p : CubeFace4D, entry x q p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  change (3 / 512 : ℝ) *
      ∑ q : CubeFace4D, ∑ p : CubeFace4D, (1 / 3 : ℝ) * (1 / 3) * entry x q p ^ 2 =
    1 / 1536 * ∑ q : CubeFace4D, ∑ p : CubeFace4D, entry x q p ^ 2
  rw [e]
  ring

/-- The angular sum of two weights of the planes: the sum over the pairs of planes of the
    product of the weights times the square of the limit numerator. -/
def angSum (σ τ : Plane → ℝ) (x : SiteZ4) : ℝ :=
  ∑ a : Plane, ∑ b : Plane, σ a * τ b * pnum a b x ^ 2

/-- The sum over the faces of two cubes of the product of the weights times the square of the
    limit of the entry. -/
theorem sum_weight_pim_sq (σ τ : Plane → ℝ) (x : SiteZ4) :
    ∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * pim q.1.2 p.1.2 x ^ 2 =
      16 * angSum σ τ x / (4 * π ^ 2 * normSq x) ^ 2 := by
  have h1 : ∀ a : Plane, ∑ p : CubeFace4D, σ a * τ p.1.2 * pim a p.1.2 x ^ 2 =
      4 * ∑ b : Plane, σ a * τ b * pim a b x ^ 2 :=
    fun a ↦ sum_cubeFace fun b ↦ σ a * τ b * pim a b x ^ 2
  have h2 : ∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * pim q.1.2 p.1.2 x ^ 2 =
      4 * ∑ a : Plane, ∑ p : CubeFace4D, σ a * τ p.1.2 * pim a p.1.2 x ^ 2 :=
    sum_cubeFace fun a ↦ ∑ p : CubeFace4D, σ a * τ p.1.2 * pim a p.1.2 x ^ 2
  have h3 : ∑ a : Plane, ∑ b : Plane, σ a * τ b * pim a b x ^ 2 =
      angSum σ τ x / (4 * π ^ 2 * normSq x) ^ 2 := by
    unfold angSum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    unfold pim
    rw [div_pow, mul_div_assoc]
  rw [h2, Finset.sum_congr rfl fun a _ ↦ h1 a, ← Finset.mul_sum, h3]
  ring

/-- **THE LIMIT OF THE KERNEL OF TWO WEIGHTED CUBES**: along the cofinite filter of `ℤ⁴`,
    `|x|⁸` times the kernel less `3 / 32` of the angular sum over `(4 π² |x|²)²` tends to
    `0`. -/
theorem tendsto_planePairKernel (σ τ : Plane → ℝ) :
    Tendsto (fun x : SiteZ4 ↦ normSq x ^ 4 * planePairKernel σ τ x -
      3 / 32 * angSum σ τ x / (4 * π ^ 2 * normSq x) ^ 2) cofinite (𝓝 0) := by
  have h0 : Tendsto (fun x : SiteZ4 ↦ (3 / 512 : ℝ) *
      ∑ q : CubeFace4D, ∑ p : CubeFace4D,
        σ q.1.2 * τ p.1.2 * (normSq x ^ 4 * entry x q p ^ 2 - pim q.1.2 p.1.2 x ^ 2))
      cofinite (𝓝 0) := by
    have h := (tendsto_finsetSum (Finset.univ : Finset CubeFace4D) fun q _ ↦
      tendsto_finsetSum (Finset.univ : Finset CubeFace4D) fun p _ ↦
        (tendsto_entry_sq q p).const_mul (σ q.1.2 * τ p.1.2)).const_mul (3 / 512 : ℝ)
    simp only [mul_zero, Finset.sum_const_zero] at h
    exact h
  have key : ∀ x : SiteZ4, (3 / 512 : ℝ) *
      ∑ q : CubeFace4D, ∑ p : CubeFace4D,
        σ q.1.2 * τ p.1.2 * (normSq x ^ 4 * entry x q p ^ 2 - pim q.1.2 p.1.2 x ^ 2) =
      normSq x ^ 4 * planePairKernel σ τ x -
        3 / 32 * angSum σ τ x / (4 * π ^ 2 * normSq x) ^ 2 := fun x ↦ by
    have e : ∑ q : CubeFace4D, ∑ p : CubeFace4D,
        σ q.1.2 * τ p.1.2 * (normSq x ^ 4 * entry x q p ^ 2 - pim q.1.2 p.1.2 x ^ 2) =
        normSq x ^ 4 *
            (∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * entry x q p ^ 2) -
          ∑ q : CubeFace4D, ∑ p : CubeFace4D, σ q.1.2 * τ p.1.2 * pim q.1.2 p.1.2 x ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    unfold planePairKernel
    rw [e, sum_weight_pim_sq]
    ring
  exact h0.congr key

/-- THE ANGULAR SUM WITH THE SIGN OF THE STRESS FIELD ON BOTH PLANES:
    `32 (3 |x|⁴ - 16 x₀² |x|² + 16 x₀⁴)`, for every site. -/
theorem sum_sg0_pnum_sq (x : SiteZ4) :
    ∑ a : Plane, ∑ b : Plane, sg0 a * sg0 b * pnum a b x ^ 2 =
      32 * (3 * normSq x ^ 2 - 16 * (x 0 : ℝ) ^ 2 * normSq x + 16 * (x 0 : ℝ) ^ 4) := by
  simp only [sum_plane, sg0_p01, sg0_p02, sg0_p03, sg0_p12, sg0_p13, sg0_p23]
  simp only [pnum, tt, p01, p02, p03, p12, p13, p23, kr_self, kr_01, kr_02, kr_03, kr_10,
    kr_12, kr_13, kr_20, kr_21, kr_23, kr_30, kr_31, kr_32, normSq, Fin.sum_univ_four]
  ring

/-- THE ANGULAR SUM WITH THE SIGN OF THE STRESS FIELD ON ONE PLANE ONLY is zero, for every
    site: the leading term of the pair of a cube field and a stress cube vanishes in every
    direction. -/
theorem sum_one_sg0_pnum_sq (x : SiteZ4) :
    ∑ a : Plane, ∑ b : Plane, (1 : ℝ) * sg0 b * pnum a b x ^ 2 = 0 := by
  simp only [sum_plane, sg0_p01, sg0_p02, sg0_p03, sg0_p12, sg0_p13, sg0_p23]
  simp only [pnum, tt, p01, p02, p03, p12, p13, p23, kr_self, kr_01, kr_02, kr_03, kr_10,
    kr_12, kr_13, kr_20, kr_21, kr_23, kr_30, kr_31, kr_32, normSq, Fin.sum_univ_four]
  ring

/-- The limit of `|x|⁸` times the kernel of two stress cubes. -/
def stressLimit (x : SiteZ4) : ℝ :=
  3 * (3 * normSq x ^ 2 - 16 * (x 0 : ℝ) ^ 2 * normSq x + 16 * (x 0 : ℝ) ^ 4) /
    (16 * π ^ 4 * normSq x ^ 2)

/-- **THE LIMIT OF THE KERNEL OF TWO STRESS CUBES**: along the cofinite filter of `ℤ⁴`,
    `|x|⁸ planePairKernel sg0 sg0 x - stressLimit x` tends to `0`. -/
theorem tendsto_stressPairKernel :
    Tendsto (fun x : SiteZ4 ↦ normSq x ^ 4 * planePairKernel sg0 sg0 x - stressLimit x)
      cofinite (𝓝 0) := by
  have key : ∀ x : SiteZ4, normSq x ^ 4 * planePairKernel sg0 sg0 x -
      3 / 32 * angSum sg0 sg0 x / (4 * π ^ 2 * normSq x) ^ 2 =
      normSq x ^ 4 * planePairKernel sg0 sg0 x - stressLimit x := fun x ↦ by
    have ha : angSum sg0 sg0 x =
        32 * (3 * normSq x ^ 2 - 16 * (x 0 : ℝ) ^ 2 * normSq x + 16 * (x 0 : ℝ) ^ 4) :=
      sum_sg0_pnum_sq x
    rw [ha]
    unfold stressLimit
    ring
  exact (tendsto_planePairKernel sg0 sg0).congr key

/-- On the axis the limit is `9 / (16 π⁴)`. -/
theorem stressLimit_ax {n : ℤ} (hn : n ≠ 0) : stressLimit (ax n) = 9 / (16 * π ^ 4) := by
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hπ : (16 * π ^ 4 : ℝ) ≠ 0 := by positivity
  unfold stressLimit
  rw [normSq_ax, ax_zero,
    div_eq_div_iff (mul_ne_zero hπ (pow_ne_zero 2 (pow_ne_zero 2 hn0))) hπ]
  ring

/-- In every direction the limit lies between `-3 / (16 π⁴)` and `9 / (16 π⁴)`. -/
theorem stressLimit_bounds {x : SiteZ4} (hQ : 0 < normSq x) :
    -3 / (16 * π ^ 4) ≤ stressLimit x ∧ stressLimit x ≤ 9 / (16 * π ^ 4) := by
  obtain ⟨hlo, hhi⟩ := stress_angle_bounds (sq_coord_le_normSq x 0)
  have hπ : (0 : ℝ) < 16 * π ^ 4 := by positivity
  have hden : (0 : ℝ) < 16 * π ^ 4 * normSq x ^ 2 := mul_pos hπ (pow_pos hQ 2)
  have h1 := mul_le_mul_of_nonneg_right hlo hπ.le
  have h2 := mul_le_mul_of_nonneg_right hhi hπ.le
  unfold stressLimit
  constructor
  · rw [div_le_div_iff₀ hπ hden]
    nlinarith [h1]
  · rw [div_le_div_iff₀ hden hπ]
    nlinarith [h2]

/-- In the cone `15 |x|² ≤ 16 x₀²` the limit is at least `6 / (16 π⁴)`. -/
theorem stressLimit_cone {x : SiteZ4} (hQ : 0 < normSq x)
    (hc : 15 * normSq x ≤ 16 * (x 0 : ℝ) ^ 2) : 6 / (16 * π ^ 4) ≤ stressLimit x := by
  have hg := stress_angle_cone hQ.le hc
  have hπ : (0 : ℝ) < 16 * π ^ 4 := by positivity
  have hden : (0 : ℝ) < 16 * π ^ 4 * normSq x ^ 2 := mul_pos hπ (pow_pos hQ 2)
  have h1 := mul_le_mul_of_nonneg_right hg hπ.le
  unfold stressLimit
  rw [div_le_div_iff₀ hπ hden]
  nlinarith [h1]

end Kernel

/-! ## Section 4. The law of two stress cubes of SU(2) at the scale of the lattice -/

section StressLaw

open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (cubePairCost)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le normSq_nonneg sq_infNorm_le_normSq)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.GaugeCurvatureDualAndStress4D (plaqStressTensorField)
open Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D
  (cubePairCost_nonneg)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (sg0 abs_sg0)
open scoped Real

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-- A displacement of sup norm at least `1` has a positive square of the norm. -/
theorem normSq_pos_of_infNorm {x : SiteZ4} (h : 1 ≤ infNormZ4 x) : 0 < normSq x := by
  have h1 : (1 : ℝ) ≤ (infNormZ4 x : ℝ) := by exact_mod_cast h
  have h2 := sq_infNorm_le_normSq x
  nlinarith [h1, h2]

/-- **THE LAW OF TWO STRESS CUBES OF SU(2) AT THE SCALE OF THE LATTICE.** For every `ε > 0`
    there is `T₀` such that for `t ≥ T₀`, an even side `M = 2 m ≥ 16 t³⁶`, `β ≥ t³⁰⁰`, every
    site `z` and every displacement `x` with `t ≤ |x|_∞ ≤ 8 t - 1`: `|x|⁸ β²` times the
    covariance of the stress fields `T₀₀` of the cubes at `z` and `z + x` is within `ε` of
    `stressLimit x`. -/
theorem su2_stress_pair_law {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqStressTensorField χ 0 0 z)
              (plaqStressTensorField χ 0 0 (atSite z x))) - stressLimit x| ≤ ε := by
  have hk := (Metric.tendsto_nhds.mp tendsto_stressPairKernel) (ε / 2) (half_pos hε)
  rw [Filter.eventually_cofinite] at hk
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ x ∈ hk.toFinset, infNormZ4 x ≤ K :=
    ⟨hk.toFinset.sup infNormZ4, fun x hx => Finset.le_sup hx⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 256 ^ 4 * (9 / 4 * cubePairCost 1 6 1) := ⟨_, rfl⟩
  have hcost := cubePairCost_nonneg 1 6 1
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (K + 1) (max 2 T₁), ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have ht2 : 2 ≤ t := (le_max_of_le_right (le_max_left 2 T₁)).trans ht
  have htK : K + 1 ≤ t := (le_max_left _ _).trans ht
  have htT : T₁ ≤ t := (le_max_of_le_right (le_max_right 2 T₁)).trans ht
  have htr : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  have hxk : dist (normSq x ^ 4 * planePairKernel sg0 sg0 x - stressLimit x) 0 < ε / 2 := by
    by_contra hcon
    have h1 := hK x (hk.mem_toFinset.mpr hcon)
    omega
  rw [Real.dist_eq, sub_zero] at hxk
  rw [stress_eq_weightedCube z, stress_eq_weightedCube (atSite z x)]
  have hp := all_plane_pairs (σ := sg0) (τ := sg0) (fun a ↦ (abs_sg0 a).le)
    (fun a ↦ (abs_sg0 a).le) he hm ht2 hM hb z (x := x) hx8
  have hN : (infNormZ4 x : ℝ) ≤ 8 * (t : ℝ) := by
    have h1 : infNormZ4 x ≤ 8 * t := by omega
    exact_mod_cast h1
  have h4 := normSq_le x
  have h5 : (infNormZ4 x : ℝ) ^ 2 ≤ (8 * (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hQ : normSq x ≤ 256 * (t : ℝ) ^ 2 := by nlinarith
  have hQ4 : normSq x ^ 4 ≤ 256 ^ 4 * (t : ℝ) ^ 8 := by
    have h7 := pow_le_pow_left₀ (normSq_nonneg x) hQ 4
    calc normSq x ^ 4 ≤ (256 * (t : ℝ) ^ 2) ^ 4 := h7
      _ = 256 ^ 4 * (t : ℝ) ^ 8 := by ring
  have ht18 : (0 : ℝ) < (t : ℝ) ^ 18 := pow_pos ht0 18
  have ht10 : (0 : ℝ) < (t : ℝ) ^ 10 := pow_pos ht0 10
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = |β ^ 2 * wCov χ β (cube4 M) (weightedCube sg0 z) (weightedCube sg0 (atSite z x)) -
        planePairKernel sg0 sg0 x| := ⟨_, rfl⟩
  rw [← hD] at hp
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact abs_nonneg _
  have hd : D ≤ 9 / 4 * cubePairCost 1 6 1 / (t : ℝ) ^ 18 := by
    rw [le_div_iff₀ ht18, mul_comm D]
    exact hp
  have h1 : normSq x ^ 4 * D ≤ C / (t : ℝ) ^ 10 := by
    have h8 : normSq x ^ 4 * D ≤
        256 ^ 4 * (t : ℝ) ^ 8 * (9 / 4 * cubePairCost 1 6 1 / (t : ℝ) ^ 18) :=
      mul_le_mul hQ4 hd hD0 (by positivity)
    have h9 : 256 ^ 4 * (t : ℝ) ^ 8 * (9 / 4 * cubePairCost 1 6 1 / (t : ℝ) ^ 18) =
        C / (t : ℝ) ^ 10 := by
      rw [eq_div_iff ht10.ne', hC]
      calc 256 ^ 4 * (t : ℝ) ^ 8 * (9 / 4 * cubePairCost 1 6 1 / (t : ℝ) ^ 18) * (t : ℝ) ^ 10
          = 256 ^ 4 * (9 / 4 * cubePairCost 1 6 1 / (t : ℝ) ^ 18 * (t : ℝ) ^ 18) := by ring
        _ = 256 ^ 4 * (9 / 4 * cubePairCost 1 6 1) := by rw [div_mul_cancel₀ _ ht18.ne']
    rw [h9] at h8
    exact h8
  have h2 : C / (t : ℝ) ^ 10 ≤ ε / 2 := by
    rw [div_le_iff₀ ht10]
    have h3 : 2 * C / ε < (t : ℝ) := hT₁.trans_le (by exact_mod_cast htT)
    rw [div_lt_iff₀ hε] at h3
    have h6 : (t : ℝ) ≤ (t : ℝ) ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6 hε.le
    linarith
  have e : normSq x ^ 4 *
        (β ^ 2 * wCov χ β (cube4 M) (weightedCube sg0 z) (weightedCube sg0 (atSite z x))) -
      stressLimit x =
      normSq x ^ 4 *
          (β ^ 2 * wCov χ β (cube4 M) (weightedCube sg0 z) (weightedCube sg0 (atSite z x)) -
            planePairKernel sg0 sg0 x) +
        (normSq x ^ 4 * planePairKernel sg0 sg0 x - stressLimit x) := by ring
  rw [e]
  have h3 := abs_add_le
    (normSq x ^ 4 *
      (β ^ 2 * wCov χ β (cube4 M) (weightedCube sg0 z) (weightedCube sg0 (atSite z x)) -
        planePairKernel sg0 sg0 x))
    (normSq x ^ 4 * planePairKernel sg0 sg0 x - stressLimit x)
  have h10 : |normSq x ^ 4 *
      (β ^ 2 * wCov χ β (cube4 M) (weightedCube sg0 z) (weightedCube sg0 (atSite z x)) -
        planePairKernel sg0 sg0 x)| = normSq x ^ 4 * D := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (normSq_nonneg x) 4), hD]
  linarith

/-- **The size of the pair of two stress cubes in every direction**: under the conditions of
    the law with `ε = 1 / (16 π⁴)`, `|x|⁸ β²` times the covariance is at most
    `10 / (16 π⁴)` in size. -/
theorem su2_stress_pair_abs :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqStressTensorField χ 0 0 z)
              (plaqStressTensorField χ 0 0 (atSite z x)))| ≤ 10 / (16 * π ^ 4) := by
  have hpos : (0 : ℝ) < 1 / (16 * π ^ 4) := by positivity
  obtain ⟨T₀, hT₀⟩ := su2_stress_pair_law hpos
  refine ⟨max T₀ 1, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have ht1 : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht2 : 1 ≤ t := (le_max_right _ _).trans ht
  have h := hT₀ he hm ht1 hM hb z hxt hx8
  obtain ⟨hlo, hhi⟩ := stressLimit_bounds (normSq_pos_of_infNorm (ht2.trans hxt))
  have e1 : (10 : ℝ) / (16 * π ^ 4) = 9 / (16 * π ^ 4) + 1 / (16 * π ^ 4) := by ring
  have e2 : (-3 : ℝ) / (16 * π ^ 4) = -(3 * (1 / (16 * π ^ 4))) := by ring
  have e3 : (9 : ℝ) / (16 * π ^ 4) = 9 * (1 / (16 * π ^ 4)) := by ring
  rw [abs_le] at h ⊢
  rw [e1]
  rw [e2] at hlo
  rw [e3] at hhi ⊢
  constructor <;> linarith [h.1, h.2, hpos.le]

/-- **The pair of two stress cubes in the cone of the axis**: under the conditions of the law
    with `ε = 1 / (16 π⁴)`, for a displacement with `15 |x|² ≤ 16 x₀²`, `|x|⁸ β²` times the
    covariance is at least `5 / (16 π⁴)`. -/
theorem su2_stress_pair_cone :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          15 * normSq x ≤ 16 * (x 0 : ℝ) ^ 2 →
            5 / (16 * π ^ 4) ≤ normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M)
              (plaqStressTensorField χ 0 0 z) (plaqStressTensorField χ 0 0 (atSite z x))) := by
  have hpos : (0 : ℝ) < 1 / (16 * π ^ 4) := by positivity
  obtain ⟨T₀, hT₀⟩ := su2_stress_pair_law hpos
  refine ⟨max T₀ 1, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8 hcone
  have ht1 : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht2 : 1 ≤ t := (le_max_right _ _).trans ht
  have h := hT₀ he hm ht1 hM hb z hxt hx8
  have hc := stressLimit_cone (normSq_pos_of_infNorm (ht2.trans hxt)) hcone
  have e1 : (5 : ℝ) / (16 * π ^ 4) = 5 * (1 / (16 * π ^ 4)) := by ring
  have e2 : (6 : ℝ) / (16 * π ^ 4) = 6 * (1 / (16 * π ^ 4)) := by ring
  rw [e2] at hc
  rw [e1]
  linarith [(abs_le.mp h).1]

end StressLaw

end

end Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
