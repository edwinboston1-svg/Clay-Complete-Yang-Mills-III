/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
import Mathlib.Analysis.Quaternion

/-!
# The curl equation of the Wilson chart field to second order, with a cubic remainder

Namespace `Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Pauli coordinates `coordinate` of an element of SU(2) and the deficit `pairDeficit` of a
pair; the chart of root 1722 (`site`, the axial transport from the origin of the chart) and
the objects of root 1723: `square` (a plaquette loop read in the frame of its site),
`component` (one Pauli coordinate of it, the chart field), `cycleDiff` (the lattice exterior
derivative of the chart field on a cube) and `actual_cube` (one face of a cube as the product
of the five others); Wilson's law `law` of SU(2) on the cubic torus and the moments of a
plaquette (`su2_plaquette_moment_bound_4D`, root 678).

## What it proves

* `table`: THE MULTIPLICATION TABLE OF THE COORDINATES. With `c` the vector of the three
  coordinates: `χ (x y) = (χ x χ y - c x · c y) / 2` and
  `c (x y) = (χ y c x + χ x c y) / 2 - (c x × c y) / 2`.
* `quat`, `quat_mul`, `norm_quat`, `norm_sub_one_sq`: `x ↦ (χ x / 2, -c x / 2)` is
  multiplicative from SU(2) to the quaternions, of norm one, and
  `‖quat x - 1‖ ^ 2 = pairDeficit 1 x`.
* `norm_prod_sub_one_le`, `norm_prod_sub_lin_le`, `norm_prod_sub_quad_le`: in a normed ring,
  for a word `u₁ ⋯ uₙ` of elements of norm at most one, with `σ = Σ ‖uᵢ - 1‖`: the product is
  within `σ` of `1`, within `σ² / 2` of `1 + Σ (uᵢ - 1)`, and within `σ³ / 6` of
  `1 + Σ (uᵢ - 1) + Σ_{i<i'} (uᵢ - 1)(uᵢ' - 1)`.
* `coord_prod_first`, `coord_prod_second`: THE PRODUCT LAW TO SECOND ORDER. For every word of
  elements of SU(2) and every coordinate `j`:
  `|c_j (u₁ ⋯ uₙ) - Σ c_j uᵢ| ≤ σ²` and
  `|c_j (u₁ ⋯ uₙ) - Σ c_j uᵢ + (1/2) Σ_{i<i'} (c uᵢ × c uᵢ')_j| ≤ (2/3) σ³`,
  with `σ` the sum of the numbers `‖quat uᵢ - 1‖`, the square roots of the deficits.
* `cubeWord`, `cubeWord_prod`: THE CUBE AS ONE WORD. The inverse of the face `(l, k)` at `x`,
  the three faces at the shifted sites, each between the chart link to its site and the
  inverse of that link, and the two other faces at `x`: twelve letters with product one.
* `cubeWord_lin`: the sum of the coordinates of the twelve letters is `cycleDiff`.
* `curl_abs`, `curl_sq`: THE CURL EQUATION TO SECOND ORDER. For three different directions:
  `|cycleDiff - curlQuad| ≤ (8/3) σ³` and `(cycleDiff - curlQuad)² ≤ 12288 D³`, with
  `curlQuad` the sum of the cross products of the chart potential of the three links at `x`
  with the chart field of the faces they lead to, and half the cross products of the ordered
  pairs of the five faces; `σ` and `D` the sum of the roots and the sum of the deficits of
  the twelve letters.
* `cube_weighted`: in a chart of the size `R`, `D` is at most a combination of plaquette
  defects with weights of total at most `6 + 6 (4 R + 1)²`.
* `mixed_fourth`, `weighted_cube`: the mixed fourth moments of plaquette defects.
* `curl_second_order`, `conditional_curl`: UNDER WILSON'S LAW. On a torus of even side at
  least four, at every `β > 0`, against every plaquette `q`:
  `∫ β⁴ (cycleDiff - curlQuad)² defect q ≤ curlCost R · fourthBound`, and the same after
  conditioning on the exterior of any ball, tested against any component of the chart field.

## The domain of the theorems

SU(2) with its trace. The table, the quaternion and the product law are statements on the
group alone: no lattice and no measure. The curl equation is a statement at every
configuration of the cubic torus of any side, for three different directions; it asks no
size of the field. The two statements under Wilson's law ask an even side `M = 2 m` with
`m ≥ 2`, `β > 0`, and the cube in the box of the chart with every coordinate below `M - 1`.

## Its place

THE FIELD IT WORKS TOWARDS: the coefficient of `1 / β` of Wilson's connected four-point
function of the cube field at a fixed lattice distance. The Wick laws of the chart (roots
2243, 2282, 2291) hold `βⁿ` times a connected function within a power of `β` of its kernel,
and their cycle equation is the estimate `signed_estimate` of root 1723: the exterior
derivative of the chart field on a cube has a mixed third moment of the order `β⁻³`. Here
that exterior derivative is its quadratic term plus a remainder whose mixed fourth moment is
of the order `β⁻⁴`: the cycle equation is held one order further, with its source written
out. The divergence equation at that order is the equation of one link (root 2328).
-/

namespace Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (ballCondGibbsMeasure ballCondExpect_eq_integral_gibbs
    ballCondExpect_linkVar_schwingerDyson_eq_zero)
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D
open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.ClayYangMillsDefs (su2OfPair su2OfPair_val su2_eq_su2OfPair su2_col0_normSq_sum
  su2_trace_re_eq_two_halfTrace)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "δ" => pairDeficit su2FundRep

/-! ## Three cases of an index -/

theorem fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (j : Fin 3) : P j := by
  fin_cases j
  exacts [h0, h1, h2]

theorem abs_sub_le_sum (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg]
  exact (abs_add_le a (-b)).trans_eq (by rw [abs_neg])

/-! ## The entries of an element and of a product -/

theorem chi_entry (x : G₂) : χ x = 2 * (x.1.1 0 0).re := by
  have h := su2_trace_re_eq_two_halfTrace x
  unfold Aperanton.ClayYangMillsDefs.su2HalfTrace at h
  exact h

theorem coord_entry (x : G₂) :
    coordinate 0 x = 2 * (x.1.1 1 0).im ∧ coordinate 1 x = -2 * (x.1.1 1 0).re ∧
      coordinate 2 x = 2 * (x.1.1 0 0).im := by
  have h := coordinate_pair (x.1.1 0 0) (x.1.1 1 0) (su2_col0_normSq_sum x)
  rwa [← su2_eq_su2OfPair x] at h

theorem entry01 (x : G₂) : x.1.1 0 1 = -star (x.1.1 1 0) := by
  conv_lhs => rw [su2_eq_su2OfPair x]
  rfl

theorem entry11 (x : G₂) : x.1.1 1 1 = star (x.1.1 0 0) := by
  conv_lhs => rw [su2_eq_su2OfPair x]
  rfl

theorem mul00 (x y : G₂) :
    (x * y).1.1 0 0 = x.1.1 0 0 * y.1.1 0 0 - star (x.1.1 1 0) * y.1.1 1 0 := by
  have h : (x * y).1.1 0 0 = x.1.1 0 0 * y.1.1 0 0 + x.1.1 0 1 * y.1.1 1 0 := by
    change (x.1.1 * y.1.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, entry01 x]
  ring

theorem mul10 (x y : G₂) :
    (x * y).1.1 1 0 = x.1.1 1 0 * y.1.1 0 0 + star (x.1.1 0 0) * y.1.1 1 0 := by
  have h : (x * y).1.1 1 0 = x.1.1 1 0 * y.1.1 0 0 + x.1.1 1 1 * y.1.1 1 0 := by
    change (x.1.1 * y.1.1) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, entry11 x]

/-- The multiplication table of the trace and of the three Pauli coordinates. -/
theorem table (x y : G₂) :
    χ (x * y) = (χ x * χ y - coordinate 0 x * coordinate 0 y - coordinate 1 x * coordinate 1 y -
      coordinate 2 x * coordinate 2 y) / 2 ∧
    coordinate 0 (x * y) = (χ y * coordinate 0 x + χ x * coordinate 0 y) / 2 -
      (coordinate 1 x * coordinate 2 y - coordinate 2 x * coordinate 1 y) / 2 ∧
    coordinate 1 (x * y) = (χ y * coordinate 1 x + χ x * coordinate 1 y) / 2 -
      (coordinate 2 x * coordinate 0 y - coordinate 0 x * coordinate 2 y) / 2 ∧
    coordinate 2 (x * y) = (χ y * coordinate 2 x + χ x * coordinate 2 y) / 2 -
      (coordinate 0 x * coordinate 1 y - coordinate 1 x * coordinate 0 y) / 2 := by
  obtain ⟨x0, x1, x2⟩ := coord_entry x
  obtain ⟨y0, y1, y2⟩ := coord_entry y
  obtain ⟨z0, z1, z2⟩ := coord_entry (x * y)
  rw [chi_entry (x * y), chi_entry x, chi_entry y, z0, z1, z2, x0, x1, x2, y0, y1, y2,
    mul00, mul10]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem chi_one : χ (1 : G₂) = 2 := by
  have h1 := pairDeficit_self su2FundRep (1 : G₂)
  rw [pairDeficit_one_left] at h1
  push_cast at h1
  linarith

/-! ## The quaternion of an element -/

/-- The unit quaternion of an element of SU(2): half the trace, and minus half the three
Pauli coordinates. -/
def quat (x : G₂) : Quaternion ℝ :=
  ⟨χ x / 2, -(coordinate 0 x / 2), -(coordinate 1 x / 2), -(coordinate 2 x / 2)⟩

theorem quat_mul (x y : G₂) : quat (x * y) = quat x * quat y := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := table x y
  apply Quaternion.ext
  · rw [Quaternion.re_mul]
    change χ (x * y) / 2 = χ x / 2 * (χ y / 2) - -(coordinate 0 x / 2) * -(coordinate 0 y / 2) -
      -(coordinate 1 x / 2) * -(coordinate 1 y / 2) - -(coordinate 2 x / 2) * -(coordinate 2 y / 2)
    rw [h₀]
    ring
  · rw [Quaternion.imI_mul]
    change -(coordinate 0 (x * y) / 2) = χ x / 2 * -(coordinate 0 y / 2) +
      -(coordinate 0 x / 2) * (χ y / 2) + -(coordinate 1 x / 2) * -(coordinate 2 y / 2) -
      -(coordinate 2 x / 2) * -(coordinate 1 y / 2)
    rw [h₁]
    ring
  · rw [Quaternion.imJ_mul]
    change -(coordinate 1 (x * y) / 2) = χ x / 2 * -(coordinate 1 y / 2) -
      -(coordinate 0 x / 2) * -(coordinate 2 y / 2) + -(coordinate 1 x / 2) * (χ y / 2) +
      -(coordinate 2 x / 2) * -(coordinate 0 y / 2)
    rw [h₂]
    ring
  · rw [Quaternion.imK_mul]
    change -(coordinate 2 (x * y) / 2) = χ x / 2 * -(coordinate 2 y / 2) +
      -(coordinate 0 x / 2) * -(coordinate 1 y / 2) -
      -(coordinate 1 x / 2) * -(coordinate 0 y / 2) + -(coordinate 2 x / 2) * (χ y / 2)
    rw [h₃]
    ring

theorem quat_one : quat 1 = 1 := by
  apply Quaternion.ext
  · change χ (1 : G₂) / 2 = 1
    rw [chi_one]
    norm_num
  · change -(coordinate 0 (1 : G₂) / 2) = 0
    rw [coord_one]
    norm_num
  · change -(coordinate 1 (1 : G₂) / 2) = 0
    rw [coord_one]
    norm_num
  · change -(coordinate 2 (1 : G₂) / 2) = 0
    rw [coord_one]
    norm_num

theorem normSq_quat (x : G₂) : Quaternion.normSq (quat x) = 1 := by
  rw [Quaternion.normSq_def']
  have hp := pauli_square x
  rw [Fin.sum_univ_three] at hp
  change (χ x / 2) ^ 2 + (-(coordinate 0 x / 2)) ^ 2 + (-(coordinate 1 x / 2)) ^ 2 +
    (-(coordinate 2 x / 2)) ^ 2 = 1
  linarith [hp]

theorem norm_quat (x : G₂) : ‖quat x‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (quat x)
  rw [normSq_quat] at h
  have h2 : ‖quat x‖ ^ 2 = 1 := by
    rw [sq]
    exact h.symm
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

theorem quat_sub_re (u : G₂) : (quat u - 1).re = -(δ 1 u) / 2 := by
  have h : (quat u - 1).re = χ u / 2 - 1 := rfl
  rw [h, pairDeficit_one_left]
  push_cast
  ring

/-- The square of the distance of the quaternion from one is the deficit. -/
theorem norm_sub_one_sq (x : G₂) : ‖quat x - 1‖ ^ 2 = δ 1 x := by
  have h := Quaternion.normSq_eq_norm_mul_self (quat x - 1)
  rw [Quaternion.normSq_def'] at h
  have hp := pauli_square x
  rw [Fin.sum_univ_three] at hp
  have e : (χ x / 2 - 1) ^ 2 + (-(coordinate 0 x / 2) - 0) ^ 2 + (-(coordinate 1 x / 2) - 0) ^ 2 +
      (-(coordinate 2 x / 2) - 0) ^ 2 = ‖quat x - 1‖ * ‖quat x - 1‖ := h
  rw [pairDeficit_one_left, sq, ← e]
  push_cast
  linarith [hp]

/-! ## The three imaginary parts as a vector, and the cross product -/

def imv (q : Quaternion ℝ) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

/-- The cross product of two vectors of three real numbers. -/
def cr (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem cr_at0 (a b : Fin 3 → ℝ) : cr a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

theorem cr_at1 (a b : Fin 3 → ℝ) : cr a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

theorem cr_at2 (a b : Fin 3 → ℝ) : cr a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem imv_zero (j : Fin 3) : imv (0 : Quaternion ℝ) j = 0 :=
  fin3 (P := fun j ↦ imv (0 : Quaternion ℝ) j = 0) rfl rfl rfl j

theorem imv_add (p q : Quaternion ℝ) (j : Fin 3) : imv (p + q) j = imv p j + imv q j :=
  fin3 (P := fun j ↦ imv (p + q) j = imv p j + imv q j) rfl rfl rfl j

theorem imv_sub (p q : Quaternion ℝ) (j : Fin 3) : imv (p - q) j = imv p j - imv q j :=
  fin3 (P := fun j ↦ imv (p - q) j = imv p j - imv q j) rfl rfl rfl j

theorem imv_mul (p q : Quaternion ℝ) (j : Fin 3) :
    imv (p * q) j = p.re * imv q j + q.re * imv p j + cr (imv p) (imv q) j := by
  revert j
  refine fin3 ?_ ?_ ?_
  · change (p * q).imI = p.re * q.imI + q.re * p.imI + (p.imJ * q.imK - p.imK * q.imJ)
    rw [Quaternion.imI_mul]
    ring
  · change (p * q).imJ = p.re * q.imJ + q.re * p.imJ + (p.imK * q.imI - p.imI * q.imK)
    rw [Quaternion.imJ_mul]
    ring
  · change (p * q).imK = p.re * q.imK + q.re * p.imK + (p.imI * q.imJ - p.imJ * q.imI)
    rw [Quaternion.imK_mul]
    ring

theorem abs_imv_le (q : Quaternion ℝ) (j : Fin 3) : |imv q j| ≤ ‖q‖ := by
  have h := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def'] at h
  have e : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = ‖q‖ * ‖q‖ := h
  revert j
  refine fin3 ?_ ?_ ?_
  · refine abs_le_of_sq_le_sq ?_ (norm_nonneg q)
    change q.imI ^ 2 ≤ ‖q‖ ^ 2
    nlinarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK]
  · refine abs_le_of_sq_le_sq ?_ (norm_nonneg q)
    change q.imJ ^ 2 ≤ ‖q‖ ^ 2
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imK]
  · refine abs_le_of_sq_le_sq ?_ (norm_nonneg q)
    change q.imK ^ 2 ≤ ‖q‖ ^ 2
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ]

theorem cr_half (a b : Fin 3 → ℝ) (j : Fin 3) :
    cr (fun i ↦ -(a i) / 2) (fun i ↦ -(b i) / 2) j = cr a b j / 4 := by
  revert j
  refine fin3 ?_ ?_ ?_
  · change -(a 1) / 2 * (-(b 2) / 2) - -(a 2) / 2 * (-(b 1) / 2) = (a 1 * b 2 - a 2 * b 1) / 4
    ring
  · change -(a 2) / 2 * (-(b 0) / 2) - -(a 0) / 2 * (-(b 2) / 2) = (a 2 * b 0 - a 0 * b 2) / 4
    ring
  · change -(a 0) / 2 * (-(b 1) / 2) - -(a 1) / 2 * (-(b 0) / 2) = (a 0 * b 1 - a 1 * b 0) / 4
    ring

theorem abs_cr_le (a b : Fin 3 → ℝ) {A B : ℝ} (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ B)
    (j : Fin 3) : |cr a b j| ≤ 2 * A * B := by
  have key (x y z t : ℝ) (hx : |x| ≤ A) (hy : |y| ≤ B) (hz : |z| ≤ A) (ht : |t| ≤ B) :
      |x * y - z * t| ≤ 2 * A * B := by
    have hA : 0 ≤ A := (abs_nonneg x).trans hx
    calc |x * y - z * t| ≤ |x * y| + |z * t| := abs_sub_le_sum _ _
      _ = |x| * |y| + |z| * |t| := by rw [abs_mul, abs_mul]
      _ ≤ A * B + A * B :=
        add_le_add (mul_le_mul hx hy (abs_nonneg _) hA) (mul_le_mul hz ht (abs_nonneg _) hA)
      _ = 2 * A * B := by ring
  revert j
  refine fin3 ?_ ?_ ?_
  · exact key _ _ _ _ (ha 1) (hb 2) (ha 2) (hb 1)
  · exact key _ _ _ _ (ha 2) (hb 0) (ha 0) (hb 2)
  · exact key _ _ _ _ (ha 0) (hb 1) (ha 1) (hb 0)

theorem cr_cont {X : Type*} [TopologicalSpace X] {f g : X → Fin 3 → ℝ}
    (hf : ∀ i, Continuous fun U ↦ f U i) (hg : ∀ i, Continuous fun U ↦ g U i) (j : Fin 3) :
    Continuous fun U ↦ cr (f U) (g U) j := by
  revert j
  refine fin3 ?_ ?_ ?_
  · exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
  · exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
  · exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

theorem quat_sub_im (u : G₂) (j : Fin 3) : imv (quat u - 1) j = -(coordinate j u) / 2 := by
  revert j
  refine fin3 ?_ ?_ ?_
  · change -(coordinate 0 u / 2) - 0 = -(coordinate 0 u) / 2
    ring
  · change -(coordinate 1 u / 2) - 0 = -(coordinate 1 u) / 2
    ring
  · change -(coordinate 2 u / 2) - 0 = -(coordinate 2 u) / 2
    ring

theorem abs_coord_le (u : G₂) (j : Fin 3) : |coordinate j u| ≤ 2 * ‖quat u - 1‖ := by
  have h := abs_imv_le (quat u - 1) j
  have e : coordinate j u = -2 * imv (quat u - 1) j := by
    rw [quat_sub_im]
    ring
  rw [e, abs_mul, abs_neg, abs_two]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-! ## A word in a normed ring to the third order -/

section Word

variable {A : Type*} [NormedRing A]

/-- The sum of the letters less one. -/
def linPart : List A → A
  | [] => 0
  | u :: l => (u - 1) + linPart l

/-- The sum of the ordered products of two letters less one. -/
def quadPart : List A → A
  | [] => 0
  | u :: l => (u - 1) * linPart l + quadPart l

/-- The sum of the distances of the letters from one. -/
def wordSize : List A → ℝ
  | [] => 0
  | u :: l => ‖u - 1‖ + wordSize l

theorem wordSize_nonneg (l : List A) : 0 ≤ wordSize l := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    change 0 ≤ ‖u - 1‖ + wordSize l
    exact add_nonneg (norm_nonneg _) ih

variable [NormOneClass A]

theorem norm_prod_le_one {l : List A} (h : ∀ u ∈ l, ‖u‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.prod_cons]
    have hu := h u (List.mem_cons.mpr (Or.inl rfl))
    have hl := ih fun w hw ↦ h w (List.mem_cons.mpr (Or.inr hw))
    calc ‖u * l.prod‖ ≤ ‖u‖ * ‖l.prod‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul hu hl (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem norm_prod_sub_one_le {l : List A} (h : ∀ u ∈ l, ‖u‖ ≤ 1) :
    ‖l.prod - 1‖ ≤ wordSize l := by
  induction l with
  | nil => simp [wordSize]
  | cons u l ih =>
    have hl := ih fun w hw ↦ h w (List.mem_cons.mpr (Or.inr hw))
    have hp := norm_prod_le_one fun w hw ↦ h w (List.mem_cons.mpr (Or.inr hw))
    have e : (u :: l).prod - 1 = (u - 1) * l.prod + (l.prod - 1) := by
      rw [List.prod_cons]
      noncomm_ring
    rw [e]
    change _ ≤ ‖u - 1‖ + wordSize l
    calc ‖(u - 1) * l.prod + (l.prod - 1)‖ ≤ ‖(u - 1) * l.prod‖ + ‖l.prod - 1‖ :=
          norm_add_le _ _
      _ ≤ ‖u - 1‖ * 1 + wordSize l :=
          add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) hl
      _ = ‖u - 1‖ + wordSize l := by rw [mul_one]

theorem norm_prod_sub_lin_le {l : List A} (h : ∀ u ∈ l, ‖u‖ ≤ 1) :
    ‖l.prod - 1 - linPart l‖ ≤ wordSize l ^ 2 / 2 := by
  induction l with
  | nil => simp [linPart, wordSize]
  | cons u l ih =>
    have hl := ih fun w hw ↦ h w (List.mem_cons.mpr (Or.inr hw))
    have h1 := norm_prod_sub_one_le fun w hw ↦ h w (List.mem_cons.mpr (Or.inr hw))
    have e : (u :: l).prod - 1 - linPart (u :: l) =
        (u - 1) * (l.prod - 1) + (l.prod - 1 - linPart l) := by
      rw [List.prod_cons]
      change u * l.prod - 1 - ((u - 1) + linPart l) = _
      noncomm_ring
    rw [e]
    change _ ≤ (‖u - 1‖ + wordSize l) ^ 2 / 2
    have hs := norm_nonneg (u - 1)
    have h2 : ‖(u - 1) * (l.prod - 1)‖ ≤ ‖u - 1‖ * wordSize l :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h1 hs)
    have h3 := norm_add_le ((u - 1) * (l.prod - 1)) (l.prod - 1 - linPart l)
    nlinarith [sq_nonneg ‖u - 1‖]

/-- A word of letters of norm at most one, less its expansion to the second order, has norm
at most a sixth of the cube of its size. -/
theorem norm_prod_sub_quad_le {l : List A} (h : ∀ u ∈ l, ‖u‖ ≤ 1) :
    ‖l.prod - 1 - linPart l - quadPart l‖ ≤ wordSize l ^ 3 / 6 := by
  induction l with
  | nil => simp [linPart, quadPart, wordSize]
  | cons u l ih =>
    have hl := ih fun w hw ↦ h w (List.mem_cons.mpr (Or.inr hw))
    have h1 := norm_prod_sub_lin_le fun w hw ↦ h w (List.mem_cons.mpr (Or.inr hw))
    have e : (u :: l).prod - 1 - linPart (u :: l) - quadPart (u :: l) =
        (u - 1) * (l.prod - 1 - linPart l) + (l.prod - 1 - linPart l - quadPart l) := by
      rw [List.prod_cons]
      change u * l.prod - 1 - ((u - 1) + linPart l) - ((u - 1) * linPart l + quadPart l) = _
      noncomm_ring
    rw [e]
    change _ ≤ (‖u - 1‖ + wordSize l) ^ 3 / 6
    have hs := norm_nonneg (u - 1)
    have hw := wordSize_nonneg l
    have h2 : ‖(u - 1) * (l.prod - 1 - linPart l)‖ ≤ ‖u - 1‖ * (wordSize l ^ 2 / 2) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h1 hs)
    have h3 := norm_add_le ((u - 1) * (l.prod - 1 - linPart l))
      (l.prod - 1 - linPart l - quadPart l)
    nlinarith [pow_nonneg hs 3, mul_nonneg (mul_nonneg hs hs) hw]

end Word

/-! ## A word of SU(2): its coordinates to the second order -/

/-- The vector of the three Pauli coordinates. -/
def cvec (u : G₂) : Fin 3 → ℝ := fun j ↦ coordinate j u

/-- The sum of the coordinate vectors of the letters. -/
def linV : List G₂ → Fin 3 → ℝ
  | [] => fun _ ↦ 0
  | u :: l => fun j ↦ coordinate j u + linV l j

/-- The sum of the deficits of the letters. -/
def defSum : List G₂ → ℝ
  | [] => 0
  | u :: l => δ 1 u + defSum l

/-- The sum of the cross products of the ordered pairs of letters. -/
def quadV : List G₂ → Fin 3 → ℝ
  | [] => fun _ ↦ 0
  | u :: l => fun j ↦ cr (cvec u) (linV l) j + quadV l j

/-- The products of a deficit and a coordinate over the pairs of letters. -/
def cubV : List G₂ → Fin 3 → ℝ
  | [] => fun _ ↦ 0
  | u :: l => fun j ↦ δ 1 u * linV l j + defSum l * coordinate j u + cubV l j

theorem quat_prod (l : List G₂) : quat l.prod = (l.map quat).prod := by
  induction l with
  | nil => simp [quat_one]
  | cons u l ih => rw [List.prod_cons, quat_mul, ih, List.map_cons, List.prod_cons]

theorem norm_le_of_mem_map {l : List G₂} : ∀ q ∈ l.map quat, ‖q‖ ≤ 1 := by
  intro q hq
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hq
  exact (norm_quat u).le

theorem defSum_nonneg (l : List G₂) : 0 ≤ defSum l := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    change 0 ≤ δ 1 u + defSum l
    exact add_nonneg (pairDeficit_nonneg su2FundRep 1 u) ih

theorem lin_re (l : List G₂) : (linPart (l.map quat)).re = -(defSum l) / 2 := by
  induction l with
  | nil =>
    change (0 : ℝ) = -(0 : ℝ) / 2
    norm_num
  | cons u l ih =>
    have h : (linPart ((u :: l).map quat)).re =
        (quat u - 1).re + (linPart (l.map quat)).re := rfl
    rw [h, ih, quat_sub_re]
    change _ = -(δ 1 u + defSum l) / 2
    ring

theorem lin_im (l : List G₂) (j : Fin 3) :
    imv (linPart (l.map quat)) j = -(linV l j) / 2 := by
  induction l with
  | nil =>
    have h : imv (linPart (([] : List G₂).map quat)) j = imv 0 j := rfl
    rw [h, imv_zero]
    change (0 : ℝ) = -(0 : ℝ) / 2
    norm_num
  | cons u l ih =>
    have h : imv (linPart ((u :: l).map quat)) j =
        imv (quat u - 1) j + imv (linPart (l.map quat)) j := by
      change imv ((quat u - 1) + linPart (l.map quat)) j = _
      exact imv_add _ _ j
    rw [h, ih, quat_sub_im]
    change _ = -(coordinate j u + linV l j) / 2
    ring

theorem quad_im (l : List G₂) (j : Fin 3) :
    imv (quadPart (l.map quat)) j = quadV l j / 4 + cubV l j / 4 := by
  induction l with
  | nil =>
    have h : imv (quadPart (([] : List G₂).map quat)) j = imv 0 j := rfl
    rw [h, imv_zero]
    change (0 : ℝ) = (0 : ℝ) / 4 + (0 : ℝ) / 4
    norm_num
  | cons u l ih =>
    have h : imv (quadPart ((u :: l).map quat)) j =
        imv ((quat u - 1) * linPart (l.map quat)) j + imv (quadPart (l.map quat)) j := by
      change imv ((quat u - 1) * linPart (l.map quat) + quadPart (l.map quat)) j = _
      exact imv_add _ _ j
    have e₁ : imv (quat u - 1) = fun i ↦ -(cvec u i) / 2 := funext fun i ↦ quat_sub_im u i
    have e₂ : imv (linPart (l.map quat)) = fun i ↦ -(linV l i) / 2 :=
      funext fun i ↦ lin_im l i
    rw [h, ih, imv_mul, quat_sub_re, lin_re, e₁, e₂, cr_half]
    change -(δ 1 u) / 2 * (-(linV l j) / 2) + -(defSum l) / 2 * (-(coordinate j u) / 2) +
        cr (cvec u) (linV l) j / 4 + (quadV l j / 4 + cubV l j / 4) =
      (cr (cvec u) (linV l) j + quadV l j) / 4 +
        (δ 1 u * linV l j + defSum l * coordinate j u + cubV l j) / 4
    ring

theorem abs_linV_le (l : List G₂) (j : Fin 3) : |linV l j| ≤ 2 * wordSize (l.map quat) := by
  induction l with
  | nil =>
    change |(0 : ℝ)| ≤ 2 * (0 : ℝ)
    simp
  | cons u l ih =>
    change |coordinate j u + linV l j| ≤ 2 * (‖quat u - 1‖ + wordSize (l.map quat))
    have h := abs_add_le (coordinate j u) (linV l j)
    linarith [abs_coord_le u j]

theorem defSum_le (l : List G₂) : defSum l ≤ wordSize (l.map quat) ^ 2 := by
  induction l with
  | nil =>
    change (0 : ℝ) ≤ (0 : ℝ) ^ 2
    norm_num
  | cons u l ih =>
    change δ 1 u + defSum l ≤ (‖quat u - 1‖ + wordSize (l.map quat)) ^ 2
    rw [← norm_sub_one_sq u]
    nlinarith [mul_nonneg (norm_nonneg (quat u - 1)) (wordSize_nonneg (l.map quat))]

theorem abs_cubV_le (l : List G₂) (j : Fin 3) :
    |cubV l j| ≤ 2 / 3 * wordSize (l.map quat) ^ 3 := by
  induction l with
  | nil =>
    change |(0 : ℝ)| ≤ 2 / 3 * (0 : ℝ) ^ 3
    simp
  | cons u l ih =>
    change |δ 1 u * linV l j + defSum l * coordinate j u + cubV l j| ≤
      2 / 3 * (‖quat u - 1‖ + wordSize (l.map quat)) ^ 3
    have s0 : 0 ≤ ‖quat u - 1‖ := norm_nonneg _
    have h1 : |δ 1 u * linV l j| ≤ ‖quat u - 1‖ ^ 2 * (2 * wordSize (l.map quat)) := by
      rw [abs_mul, abs_of_nonneg (pairDeficit_nonneg su2FundRep 1 u), ← norm_sub_one_sq u]
      exact mul_le_mul_of_nonneg_left (abs_linV_le l j) (sq_nonneg _)
    have h2 : |defSum l * coordinate j u| ≤
        wordSize (l.map quat) ^ 2 * (2 * ‖quat u - 1‖) := by
      rw [abs_mul, abs_of_nonneg (defSum_nonneg l)]
      exact mul_le_mul (defSum_le l) (abs_coord_le u j) (abs_nonneg _) (sq_nonneg _)
    have h3 := abs_add_le (δ 1 u * linV l j + defSum l * coordinate j u) (cubV l j)
    have h4 := abs_add_le (δ 1 u * linV l j) (defSum l * coordinate j u)
    nlinarith [pow_nonneg s0 3]

/-- The coordinates of a product to the first order. -/
theorem coord_prod_first (l : List G₂) (j : Fin 3) :
    |coordinate j l.prod - linV l j| ≤ wordSize (l.map quat) ^ 2 := by
  have h := norm_prod_sub_lin_le (l := l.map quat) norm_le_of_mem_map
  rw [← quat_prod] at h
  have hj := (abs_imv_le _ j).trans h
  have e : imv (quat l.prod - 1 - linPart (l.map quat)) j =
      -(coordinate j l.prod - linV l j) / 2 := by
    rw [imv_sub, quat_sub_im, lin_im]
    ring
  rw [e, abs_div, abs_neg, abs_two] at hj
  linarith

/-- THE PRODUCT LAW TO SECOND ORDER: the coordinates of a product of elements of SU(2) are
the sum of the coordinates less half the cross products of the ordered pairs, up to two
thirds of the cube of the size of the word. -/
theorem coord_prod_second (l : List G₂) (j : Fin 3) :
    |coordinate j l.prod - linV l j + quadV l j / 2| ≤
      2 / 3 * wordSize (l.map quat) ^ 3 := by
  have h := norm_prod_sub_quad_le (l := l.map quat) norm_le_of_mem_map
  rw [← quat_prod] at h
  have hj := (abs_imv_le _ j).trans h
  have e : imv (quat l.prod - 1 - linPart (l.map quat) - quadPart (l.map quat)) j =
      -(coordinate j l.prod - linV l j + quadV l j / 2) / 2 - cubV l j / 4 := by
    rw [imv_sub, imv_sub, quat_sub_im, lin_im, quad_im]
    ring
  rw [e] at hj
  obtain ⟨a1, a2⟩ := abs_le.mp hj
  obtain ⟨b1, b2⟩ := abs_le.mp (abs_cubV_le l j)
  rw [abs_le]
  constructor <;> linarith

/-- The square of the size of a word is at most its length times the sum of its deficits. -/
theorem wordSize_sq_le (l : List G₂) :
    wordSize (l.map quat) ^ 2 ≤ (l.length : ℝ) * defSum l := by
  induction l with
  | nil =>
    change (0 : ℝ) ^ 2 ≤ ((0 : ℕ) : ℝ) * 0
    norm_num
  | cons u l ih =>
    have d0 := defSum_nonneg l
    have n0 : (0 : ℝ) ≤ (l.length : ℝ) := Nat.cast_nonneg _
    change (‖quat u - 1‖ + wordSize (l.map quat)) ^ 2 ≤
      ((l.length + 1 : ℕ) : ℝ) * (δ 1 u + defSum l)
    rw [← norm_sub_one_sq u, Nat.cast_add, Nat.cast_one]
    by_cases hn : (l.length : ℝ) = 0
    · have hw : wordSize (l.map quat) = 0 := by
        rw [hn, zero_mul] at ih
        exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ih (sq_nonneg _))
      rw [hw, hn]
      linarith
    · have hp : 0 < (l.length : ℝ) := lt_of_le_of_ne n0 (Ne.symm hn)
      have key : (l.length : ℝ) * (((l.length : ℝ) + 1) * (‖quat u - 1‖ ^ 2 + defSum l) -
            (‖quat u - 1‖ + wordSize (l.map quat)) ^ 2) =
          ((l.length : ℝ) * ‖quat u - 1‖ - wordSize (l.map quat)) ^ 2 +
            ((l.length : ℝ) + 1) * ((l.length : ℝ) * defSum l - wordSize (l.map quat) ^ 2) := by
        ring
      have hY : (l.length : ℝ) * 0 ≤ (l.length : ℝ) *
          (((l.length : ℝ) + 1) * (‖quat u - 1‖ ^ 2 + defSum l) -
            (‖quat u - 1‖ + wordSize (l.map quat)) ^ 2) := by
        rw [key, mul_zero]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sub_nonneg.mpr ih))
      linarith [le_of_mul_le_mul_left hY hp]

/-! ## The cube as one word -/

variable {M : ℕ}

local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "P" => Plaquette4D N
local notation "S" => Site4D N

/-- The link `(x, μ)` in the gauge of the chart. -/
def chartLink (v x : S) (μ : Fin 4) (U : Ω) : G₂ :=
  site v x U * U (x, μ) * (site v (shiftSite4D x μ) U)⁻¹

/-- The three coordinates of the chart field of the square `(l, k)` at `x`. -/
def chartField (v x : S) (l k : Fin 4) (U : Ω) : Fin 3 → ℝ := fun i ↦ component v i l k x U

/-- The three coordinates of the link `(x, μ)` in the gauge of the chart. -/
def chartPotential (v x : S) (μ : Fin 4) (U : Ω) : Fin 3 → ℝ :=
  fun i ↦ coordinate i (chartLink v x μ U)

/-- The twelve letters of a cube. -/
def cubeWord (v x : S) (l k d : Fin 4) (U : Ω) : List G₂ :=
  [(square v x l k U)⁻¹,
    chartLink v x l U, square v (shiftSite4D x l) k d U, (chartLink v x l U)⁻¹,
    square v x l d U,
    chartLink v x d U, square v (shiftSite4D x d) l k U, (chartLink v x d U)⁻¹,
    (square v x k d U)⁻¹,
    chartLink v x k U, square v (shiftSite4D x k) d l U, (chartLink v x k U)⁻¹]

/-- The quadratic term of the curl equation. -/
def curlQuad (v x : S) (l k d : Fin 4) (U : Ω) (j : Fin 3) : ℝ :=
  cr (chartPotential v x l U) (chartField v (shiftSite4D x l) k d U) j +
  cr (chartPotential v x d U) (chartField v (shiftSite4D x d) l k U) j +
  cr (chartPotential v x k U) (chartField v (shiftSite4D x k) d l U) j +
  (cr (chartField v (shiftSite4D x l) k d U) (chartField v x l d U) j +
    cr (chartField v (shiftSite4D x l) k d U) (chartField v (shiftSite4D x d) l k U) j -
    cr (chartField v (shiftSite4D x l) k d U) (chartField v x k d U) j +
    cr (chartField v (shiftSite4D x l) k d U) (chartField v (shiftSite4D x k) d l U) j +
    cr (chartField v x l d U) (chartField v (shiftSite4D x d) l k U) j -
    cr (chartField v x l d U) (chartField v x k d U) j +
    cr (chartField v x l d U) (chartField v (shiftSite4D x k) d l U) j -
    cr (chartField v (shiftSite4D x d) l k U) (chartField v x k d U) j +
    cr (chartField v (shiftSite4D x d) l k U) (chartField v (shiftSite4D x k) d l U) j -
    cr (chartField v x k d U) (chartField v (shiftSite4D x k) d l U) j) / 2

theorem shifted_eq (v x : S) (l k d : Fin 4) (U : Ω) :
    shifted v x l k d U =
      chartLink v x d U * square v (shiftSite4D x d) l k U * (chartLink v x d U)⁻¹ := by
  unfold shifted square inFrame chartLink
  group

/-- The twelve letters of a cube multiply to one. -/
theorem cubeWord_prod (v x : S) {l k d : Fin 4} (hlk : l ≠ k) (hld : l ≠ d) (hkd : k ≠ d)
    (U : Ω) : (cubeWord v x l k d U).prod = 1 := by
  have h := actual_cube v x hlk hld hkd U
  rw [shifted_eq, shifted_eq, shifted_eq] at h
  have hs : square v (shiftSite4D x k) d l U = (square v (shiftSite4D x k) l d U)⁻¹ :=
    frame_swap (site v (shiftSite4D x k)) (shiftSite4D x k) l d U
  simp only [cubeWord, List.prod_cons, List.prod_nil, mul_one]
  rw [hs, h]
  group

/-- The sum of the coordinates of the twelve letters is the exterior derivative of the chart
field on the cube. -/
theorem cubeWord_lin (v x : S) (l k d : Fin 4) (j : Fin 3) (U : Ω) :
    linV (cubeWord v x l k d U) j = cycleDiff v j x l k d U := by
  have sk : component v j d l x U = -component v j l d x U := component_skew v j l d x U
  simp only [cubeWord, linV, coord_inv]
  unfold cycleDiff
  rw [sk]
  unfold component
  ring

theorem cubeWord_quad (v x : S) (l k d : Fin 4) (j : Fin 3) (U : Ω) :
    quadV (cubeWord v x l k d U) j / 2 =
      curlQuad v x l k d U j -
        cr (chartField v x l k U) (fun i ↦ cycleDiff v i x l k d U) j / 2 := by
  have sk : ∀ i, coordinate i (square v x d l U) = -coordinate i (square v x l d U) :=
    fun i ↦ component_skew v i l d x U
  revert j
  refine fin3 ?_ ?_ ?_
  all_goals
    simp only [cubeWord, quadV, linV, cvec, curlQuad, chartField, chartPotential, cycleDiff,
      component, sk, coord_inv, cr_at0, cr_at1, cr_at2]
    ring

/-- THE CURL EQUATION TO SECOND ORDER, at every configuration: the exterior derivative of the
chart field on a cube is its quadratic term up to eight thirds of the cube of the size of the
word of the cube. -/
theorem curl_abs (v x : S) {l k d : Fin 4} (hlk : l ≠ k) (hld : l ≠ d) (hkd : k ≠ d)
    (j : Fin 3) (U : Ω) :
    |cycleDiff v j x l k d U - curlQuad v x l k d U j| ≤
      8 / 3 * wordSize ((cubeWord v x l k d U).map quat) ^ 3 := by
  have hp : (cubeWord v x l k d U).prod = 1 := cubeWord_prod v x hlk hld hkd U
  have h2 := coord_prod_second (cubeWord v x l k d U) j
  rw [hp, coord_one, cubeWord_lin, cubeWord_quad] at h2
  have h1 : ∀ i, |cycleDiff v i x l k d U| ≤
      wordSize ((cubeWord v x l k d U).map quat) ^ 2 := by
    intro i
    have h := coord_prod_first (cubeWord v x l k d U) i
    rw [hp, coord_one, cubeWord_lin, zero_sub, abs_neg] at h
    exact h
  have hw : ∀ i, |chartField v x l k U i| ≤
      2 * wordSize ((cubeWord v x l k d U).map quat) := by
    intro i
    have h := abs_coord_le (square v x l k U)⁻¹ i
    rw [coord_inv, abs_neg] at h
    have hle : ‖quat (square v x l k U)⁻¹ - 1‖ ≤
        wordSize ((cubeWord v x l k d U).map quat) := by
      change ‖quat (square v x l k U)⁻¹ - 1‖ ≤
        ‖quat (square v x l k U)⁻¹ - 1‖ + wordSize (List.map quat _)
      exact le_add_of_nonneg_right (wordSize_nonneg _)
    exact h.trans (by linarith)
  have hc : |cr (chartField v x l k U) (fun i ↦ cycleDiff v i x l k d U) j| ≤
      4 * wordSize ((cubeWord v x l k d U).map quat) ^ 3 :=
    (abs_cr_le (chartField v x l k U) (fun i ↦ cycleDiff v i x l k d U) hw h1 j).trans_eq
      (by ring)
  obtain ⟨a1, a2⟩ := abs_le.mp h2
  obtain ⟨b1, b2⟩ := abs_le.mp hc
  rw [abs_le]
  constructor <;> linarith

/-- THE CURL EQUATION TO SECOND ORDER, in the deficits: the square of the remainder is at
most `12288` times the cube of the sum of the deficits of the twelve letters. -/
theorem curl_sq (v x : S) {l k d : Fin 4} (hlk : l ≠ k) (hld : l ≠ d) (hkd : k ≠ d)
    (j : Fin 3) (U : Ω) :
    (cycleDiff v j x l k d U - curlQuad v x l k d U j) ^ 2 ≤
      12288 * defSum (cubeWord v x l k d U) ^ 3 := by
  have h := curl_abs v x hlk hld hkd j U
  have hs := wordSize_sq_le (cubeWord v x l k d U)
  have hlen : ((cubeWord v x l k d U).length : ℝ) = 12 := by
    have h12 : (cubeWord v x l k d U).length = 12 := rfl
    rw [h12]
    norm_num
  rw [hlen] at hs
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h1
  have h2 := pow_le_pow_left₀ (sq_nonneg (wordSize ((cubeWord v x l k d U).map quat))) hs 3
  have h1' : (cycleDiff v j x l k d U - curlQuad v x l k d U j) ^ 2 ≤
      64 / 9 * wordSize ((cubeWord v x l k d U).map quat) ^ 6 := h1.trans_eq (by ring)
  have h2' : wordSize ((cubeWord v x l k d U).map quat) ^ 6 ≤
      1728 * defSum (cubeWord v x l k d U) ^ 3 := by
    calc wordSize ((cubeWord v x l k d U).map quat) ^ 6
        = (wordSize ((cubeWord v x l k d U).map quat) ^ 2) ^ 3 := by ring
      _ ≤ (12 * defSum (cubeWord v x l k d U)) ^ 3 := h2
      _ = 1728 * defSum (cubeWord v x l k d U) ^ 3 := by ring
  linarith

/-! ## Continuity -/

theorem chartLink_cont (v x : S) (μ : Fin 4) : Continuous (chartLink v x μ) :=
  ((site_cont v x).mul (continuous_apply (x, μ))).mul (site_cont v (shiftSite4D x μ)).inv

theorem cycleDiff_cont (v : S) (j : Fin 3) (x : S) (l k d : Fin 4) :
    Continuous (cycleDiff v j x l k d) :=
  (((component_cont v j k d _).sub (component_cont v j k d x)).add
    ((component_cont v j d l _).sub (component_cont v j d l x))).add
    ((component_cont v j l k _).sub (component_cont v j l k x))

theorem curlQuad_cont (v x : S) (l k d : Fin 4) (j : Fin 3) :
    Continuous fun U ↦ curlQuad v x l k d U j := by
  have F (y : S) (a b : Fin 4) : ∀ i, Continuous fun U ↦ chartField v y a b U i :=
    fun i ↦ component_cont v i a b y
  have A (μ : Fin 4) : ∀ i, Continuous fun U ↦ chartPotential v x μ U i :=
    fun i ↦ (coord_cont i).comp (chartLink_cont v x μ)
  have c1 := cr_cont (A l) (F (shiftSite4D x l) k d) j
  have c2 := cr_cont (A d) (F (shiftSite4D x d) l k) j
  have c3 := cr_cont (A k) (F (shiftSite4D x k) d l) j
  have b1 := cr_cont (F (shiftSite4D x l) k d) (F x l d) j
  have b2 := cr_cont (F (shiftSite4D x l) k d) (F (shiftSite4D x d) l k) j
  have b3 := cr_cont (F (shiftSite4D x l) k d) (F x k d) j
  have b4 := cr_cont (F (shiftSite4D x l) k d) (F (shiftSite4D x k) d l) j
  have b5 := cr_cont (F x l d) (F (shiftSite4D x d) l k) j
  have b6 := cr_cont (F x l d) (F x k d) j
  have b7 := cr_cont (F x l d) (F (shiftSite4D x k) d l) j
  have b8 := cr_cont (F (shiftSite4D x d) l k) (F x k d) j
  have b9 := cr_cont (F (shiftSite4D x d) l k) (F (shiftSite4D x k) d l) j
  have b10 := cr_cont (F x k d) (F (shiftSite4D x k) d l) j
  exact ((c1.add c2).add c3).add
    ((((((((((b1.add b2).sub b3).add b4).add b5).sub b6).add b7).sub b8).add b9).sub
      b10).div_const 2)

theorem curl_diff_cont (v x : S) (l k d : Fin 4) (j : Fin 3) :
    Continuous fun U ↦ cycleDiff v j x l k d U - curlQuad v x l k d U j :=
  (cycleDiff_cont v j x l k d).sub (curlQuad_cont v x l k d j)

variable [NeZero M]

/-! ## The deficits of the cube under plaquette defects -/

/-- A weighted sum of the plaquette defects. -/
def wsum (w : P → ℝ) (U : Ω) : ℝ := ∑ p, w p * defect p U

theorem wsum_cont (w : P → ℝ) : Continuous (wsum w) := by
  unfold wsum
  exact continuous_finsetSum _ fun p _ ↦ continuous_const.mul (defect_cont p)

theorem wsum_nonneg {w : P → ℝ} (hw : ∀ p, 0 ≤ w p) (U : Ω) : 0 ≤ wsum w U := by
  unfold wsum
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (defect_nn p U)

/-- A function of the configuration that lies below a combination of plaquette defects with
weights that are not negative and of total at most `c`. -/
def Weighted (c : ℝ) (D : Ω → ℝ) : Prop :=
  ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ ∑ p, w p ≤ c ∧ ∀ U, D U ≤ wsum w U

theorem Weighted.add {a b : ℝ} {D₁ D₂ : Ω → ℝ} (h₁ : Weighted a D₁) (h₂ : Weighted b D₂) :
    Weighted (a + b) (fun U ↦ D₁ U + D₂ U) := by
  obtain ⟨w₁, n₁, s₁, b₁⟩ := h₁
  obtain ⟨w₂, n₂, s₂, b₂⟩ := h₂
  refine ⟨fun p ↦ w₁ p + w₂ p, fun p ↦ add_nonneg (n₁ p) (n₂ p), ?_, fun U ↦ ?_⟩
  · rw [Finset.sum_add_distrib]
    exact add_le_add s₁ s₂
  · have e : wsum (fun p ↦ w₁ p + w₂ p) U = wsum w₁ U + wsum w₂ U := by
      change ∑ p, (w₁ p + w₂ p) * defect p U =
        ∑ p, w₁ p * defect p U + ∑ p, w₂ p * defect p U
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [e]
    exact add_le_add (b₁ U) (b₂ U)

theorem Weighted.of_face {D : Ω → ℝ} (p : P) (h : ∀ U, D U ≤ defect p U) : Weighted 1 D := by
  refine ⟨fun q ↦ if q = p then 1 else 0, fun _ ↦ by dsimp only; split_ifs <;> norm_num,
    by simp, fun U ↦ ?_⟩
  simpa [wsum] using h U

theorem Weighted.of_area {a : ℝ} {f g : Ω → G₂} (h : AreaBound a f g) :
    Weighted (a ^ 2) (fun U ↦ δ (f U) (g U)) := h

theorem Weighted.congr {a : ℝ} {D D' : Ω → ℝ} (h : Weighted a D) (he : ∀ U, D' U = D U) :
    Weighted a D' := by
  obtain ⟨w, n, s, b⟩ := h
  exact ⟨w, n, s, fun U ↦ (he U).trans_le (b U)⟩

theorem Weighted.mono {a b : ℝ} {D : Ω → ℝ} (h : Weighted a D) (hab : a ≤ b) :
    Weighted b D := by
  obtain ⟨w, n, s, c⟩ := h
  exact ⟨w, n, s.trans hab, c⟩

/-- The deficit of a chart link under plaquette defects of total weight `(4 R + 1)²`. -/
theorem chartLink_weighted {R : ℕ} (v x : S) (μ : Fin 4) (hx : inBox4D R (x + v))
    (hμ : ((x + v) μ).val + 1 < M) :
    Weighted (length R ^ 2) (fun U ↦ δ 1 (chartLink v x μ U)) := by
  have h := (adjacent v x μ hμ).mono (by positivity)
    (show (height (x + v) : ℝ) + 1 ≤ length R from add_le_add (height_le hx) le_rfl)
  refine (Weighted.of_area h).congr fun U ↦ ?_
  have e := pairDeficit_mul_right su2FundRep (site v x U)
    (site v (shiftSite4D x μ) U * (U (x, μ))⁻¹) (U (x, μ) * (site v (shiftSite4D x μ) U)⁻¹)
  have e1 : site v (shiftSite4D x μ) U * (U (x, μ))⁻¹ *
      (U (x, μ) * (site v (shiftSite4D x μ) U)⁻¹) = 1 := by group
  have e2 : site v x U * (U (x, μ) * (site v (shiftSite4D x μ) U)⁻¹) = chartLink v x μ U := by
    unfold chartLink
    group
  rw [e1, e2, pairDeficit_comm] at e
  exact e

/-- The sum of the deficits of the twelve letters of a cube in a chart of the size `R` lies
below plaquette defects of total weight `6 + 6 (4 R + 1)²`. -/
theorem cube_weighted {R : ℕ} (v x : S) {l k d : Fin 4} (hlk : l ≠ k) (hld : l ≠ d)
    (hkd : k ≠ d) (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) :
    Weighted (6 + 6 * length R ^ 2) (fun U ↦ defSum (cubeWord v x l k d U)) := by
  have hinv (g : Ω → G₂) : ∀ U, δ 1 (g U)⁻¹ = δ 1 (g U) := fun U ↦ by
    simpa only [inv_one] using pairDeficit_inv su2FundRep 1 (g U)
  obtain ⟨p₁, h₁⟩ := inverted_defect hlk x (site v x)
  obtain ⟨p₂, h₂⟩ := loop_defect (shiftSite4D x l) hkd
  obtain ⟨p₃, h₃⟩ := loop_defect x hld
  obtain ⟨p₄, h₄⟩ := loop_defect (shiftSite4D x d) hlk
  obtain ⟨p₅, h₅⟩ := inverted_defect hkd x (site v x)
  obtain ⟨p₆, h₆⟩ := loop_defect (shiftSite4D x k) hld.symm
  have f₁ : Weighted 1 (fun U ↦ δ 1 (square v x l k U)⁻¹) :=
    Weighted.of_face p₁ fun U ↦ (h₁ U).le
  have f₂ : Weighted 1 (fun U ↦ δ 1 (square v (shiftSite4D x l) k d U)) :=
    Weighted.of_face p₂ fun U ↦ (h₂ (site v (shiftSite4D x l)) U).le
  have f₃ : Weighted 1 (fun U ↦ δ 1 (square v x l d U)) :=
    Weighted.of_face p₃ fun U ↦ (h₃ (site v x) U).le
  have f₄ : Weighted 1 (fun U ↦ δ 1 (square v (shiftSite4D x d) l k U)) :=
    Weighted.of_face p₄ fun U ↦ (h₄ (site v (shiftSite4D x d)) U).le
  have f₅ : Weighted 1 (fun U ↦ δ 1 (square v x k d U)⁻¹) :=
    Weighted.of_face p₅ fun U ↦ (h₅ U).le
  have f₆ : Weighted 1 (fun U ↦ δ 1 (square v (shiftSite4D x k) d l U)) :=
    Weighted.of_face p₆ fun U ↦ (h₆ (site v (shiftSite4D x k)) U).le
  have gl := chartLink_weighted v x l hx (h l)
  have gd := chartLink_weighted v x d hx (h d)
  have gk := chartLink_weighted v x k hx (h k)
  have gl' : Weighted (length R ^ 2) (fun U ↦ δ 1 (chartLink v x l U)⁻¹) :=
    gl.congr (hinv _)
  have gd' : Weighted (length R ^ 2) (fun U ↦ δ 1 (chartLink v x d U)⁻¹) :=
    gd.congr (hinv _)
  have gk' : Weighted (length R ^ 2) (fun U ↦ δ 1 (chartLink v x k U)⁻¹) :=
    gk.congr (hinv _)
  have tot := f₁.add (gl.add (f₂.add (gl'.add (f₃.add (gd.add (f₄.add (gd'.add
    (f₅.add (gk.add (f₆.add gk'))))))))))
  refine (tot.congr fun U ↦ ?_).mono (le_of_eq (by ring))
  simp only [cubeWord, defSum, add_zero]

/-! ## The mixed fourth moments of the plaquette defects -/

def fourthBound : ℝ := (6 / Real.exp 1) ^ 4 * 9

theorem fourthBound_nn : 0 ≤ fourthBound := by
  unfold fourthBound
  positivity

variable {β : ℝ} {m : ℕ}

theorem fourth_moment (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (p : P) :
    (∫ U, (β * defect p U) ^ 4 ∂law M β) ≤ fourthBound := by
  have hc : Continuous (fun U : Ω ↦ (β * defect p U) ^ 4) :=
    (continuous_const.mul (defect_cont p)).pow 4
  rw [full β hc]
  exact (su2_plaquette_moment_bound_4D («N» := N) (p := p) p.2.1.1 (Or.inl rfl)
    he hm hb 4).trans_eq (by unfold fourthBound; push_cast; ring)

theorem mixed_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (p q l t : P) :
    (∫ U, β ^ 4 * defect p U * defect q U * defect l U * defect t U ∂law M β) ≤
      fourthBound := by
  let A (p : P) (U : Ω) := (β * defect p U) ^ 4
  let F (U : Ω) := β ^ 4 * defect p U * defect q U * defect l U * defect t U
  have hc (s : P) : Continuous (A s) := (continuous_const.mul (defect_cont s)).pow 4
  have hi (s) := integrable β (hc s)
  have hf : Continuous F :=
    (((continuous_const.mul (defect_cont p)).mul (defect_cont q)).mul (defect_cont l)).mul
      (defect_cont t)
  have hj : Integrable (fun U ↦ A p U + A q U) (law M β) := (hi p).add (hi q)
  have hj' : Integrable (fun U ↦ (A p U + A q U) + A l U) (law M β) := hj.add (hi l)
  have hk : ∀ U, 4 * F U ≤ ((A p U + A q U) + A l U) + A t U := by
    intro U
    have h1 := sq_nonneg ((β * defect p U) ^ 2 - (β * defect q U) ^ 2)
    have h2 := sq_nonneg ((β * defect l U) ^ 2 - (β * defect t U) ^ 2)
    have h3 := sq_nonneg ((β * defect p U) * (β * defect q U) -
      (β * defect l U) * (β * defect t U))
    unfold F A
    linarith only [h1, h2, h3]
  have hk' : (∫ U, 4 * F U ∂law M β) ≤ ∫ U, ((A p U + A q U) + A l U) + A t U ∂law M β :=
    integral_mono ((integrable β hf).const_mul 4) (hj'.add (hi t)) hk
  rw [integral_const_mul, integral_add hj' (hi t), integral_add hj (hi l),
    integral_add (hi p) (hi q)] at hk'
  have hh (s : P) : (∫ U, A s U ∂law M β) ≤ fourthBound := fourth_moment he hm hb s
  change (∫ U, F U ∂law M β) ≤ _
  linarith only [hk', hh p, hh q, hh l, hh t]

theorem weighted_step {G : Ω → ℝ} (hG : Continuous G) {c : ℝ} {w : P → ℝ}
    (hw : ∀ p, 0 ≤ w p) (h : ∀ p, (∫ U, defect p U * G U ∂law M β) ≤ c) :
    (∫ U, wsum w U * G U ∂law M β) ≤ (∑ p, w p) * c := by
  have hi (p : P) : Integrable (fun U ↦ w p * (defect p U * G U)) (law M β) :=
    integrable β (continuous_const.mul ((defect_cont p).mul hG))
  have he : (fun U : Ω ↦ wsum w U * G U) = fun U ↦ ∑ p, w p * (defect p U * G U) := by
    funext U
    unfold wsum
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [he, integral_finsetSum _ fun p _ ↦ hi p, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h p) (hw p)

/-- The cube of a weighted sum of plaquette defects against one more defect. -/
theorem weighted_cube (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) {w : P → ℝ}
    (hw : ∀ p, 0 ≤ w p) (q : P) :
    (∫ U, β ^ 4 * wsum w U ^ 3 * defect q U ∂law M β) ≤ (∑ p, w p) ^ 3 * fourthBound := by
  have hD := wsum_cont w
  have dq := defect_cont q
  have s1 (p₁ p₂ : P) :
      (∫ U, wsum w U * (β ^ 4 * defect p₁ U * defect p₂ U * defect q U) ∂law M β) ≤
        (∑ p, w p) * fourthBound := by
    refine weighted_step (G := fun U ↦ β ^ 4 * defect p₁ U * defect p₂ U * defect q U)
      (((continuous_const.mul (defect_cont p₁)).mul (defect_cont p₂)).mul dq) hw fun p ↦ ?_
    have e : ∀ U : Ω, defect p U * (β ^ 4 * defect p₁ U * defect p₂ U * defect q U) =
        β ^ 4 * defect p U * defect p₁ U * defect p₂ U * defect q U := fun U ↦ by ring
    simpa only [e] using mixed_fourth he hm hb p p₁ p₂ q
  have s2 (p₁ : P) :
      (∫ U, wsum w U * (β ^ 4 * wsum w U * defect p₁ U * defect q U) ∂law M β) ≤
        (∑ p, w p) * ((∑ p, w p) * fourthBound) := by
    refine weighted_step (G := fun U ↦ β ^ 4 * wsum w U * defect p₁ U * defect q U)
      (((continuous_const.mul hD).mul (defect_cont p₁)).mul dq) hw fun p ↦ ?_
    have e : ∀ U : Ω, defect p U * (β ^ 4 * wsum w U * defect p₁ U * defect q U) =
        wsum w U * (β ^ 4 * defect p U * defect p₁ U * defect q U) := fun U ↦ by ring
    simpa only [e] using s1 p p₁
  have s3 : (∫ U, wsum w U * (β ^ 4 * wsum w U * wsum w U * defect q U) ∂law M β) ≤
      (∑ p, w p) * ((∑ p, w p) * ((∑ p, w p) * fourthBound)) := by
    refine weighted_step (G := fun U ↦ β ^ 4 * wsum w U * wsum w U * defect q U)
      (((continuous_const.mul hD).mul hD).mul dq) hw fun p ↦ ?_
    have e : ∀ U : Ω, defect p U * (β ^ 4 * wsum w U * wsum w U * defect q U) =
        wsum w U * (β ^ 4 * wsum w U * defect p U * defect q U) := fun U ↦ by ring
    simpa only [e] using s2 p
  have e : (fun U : Ω ↦ β ^ 4 * wsum w U ^ 3 * defect q U) =
      fun U ↦ wsum w U * (β ^ 4 * wsum w U * wsum w U * defect q U) := by
    funext U
    ring
  rw [e]
  exact s3.trans_eq (by ring)

/-! ## The curl equation to second order under Wilson's law -/

/-- The constant of the remainder of the curl equation in a chart of the size `R`. -/
def curlCost (R : ℕ) : ℝ := 12288 * (6 + 6 * length R ^ 2) ^ 3

theorem curlCost_nn (R : ℕ) : 0 ≤ curlCost R := by
  unfold curlCost length
  positivity

/-- THE CURL EQUATION TO SECOND ORDER UNDER WILSON'S LAW: the exterior derivative of the
chart field on a cube less its quadratic term has a mixed fourth moment of the order
`β⁻⁴` against every plaquette. -/
theorem curl_second_order (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) {R : ℕ} (j : Fin 3)
    (v x : S) {l k d : Fin 4} (hlk : l ≠ k) (hld : l ≠ d) (hkd : k ≠ d)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) (q : P) :
    (∫ U, β ^ 4 * (cycleDiff v j x l k d U - curlQuad v x l k d U j) ^ 2 * defect q U
      ∂law M β) ≤ curlCost R * fourthBound := by
  obtain ⟨w, hw, hs, hD⟩ := cube_weighted v x hlk hld hkd hx h
  have hcont := curl_diff_cont v x l k d j
  have hpt : ∀ U, β ^ 4 * (cycleDiff v j x l k d U - curlQuad v x l k d U j) ^ 2 *
      defect q U ≤ 12288 * (β ^ 4 * wsum w U ^ 3 * defect q U) := by
    intro U
    have h1 := curl_sq v x hlk hld hkd j U
    have h2 : defSum (cubeWord v x l k d U) ^ 3 ≤ wsum w U ^ 3 :=
      pow_le_pow_left₀ (defSum_nonneg _) (hD U) 3
    have h3 : 0 ≤ β ^ 4 * defect q U := mul_nonneg (pow_nonneg hb.le 4) (defect_nn q U)
    calc β ^ 4 * (cycleDiff v j x l k d U - curlQuad v x l k d U j) ^ 2 * defect q U
        = (cycleDiff v j x l k d U - curlQuad v x l k d U j) ^ 2 *
          (β ^ 4 * defect q U) := by ring
      _ ≤ (12288 * wsum w U ^ 3) * (β ^ 4 * defect q U) :=
          mul_le_mul_of_nonneg_right
            (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) h3
      _ = 12288 * (β ^ 4 * wsum w U ^ 3 * defect q U) := by ring
  have hi₁ : Integrable (fun U ↦ β ^ 4 *
      (cycleDiff v j x l k d U - curlQuad v x l k d U j) ^ 2 * defect q U) (law M β) :=
    integrable β ((continuous_const.mul (hcont.pow 2)).mul (defect_cont q))
  have hi₂ : Integrable (fun U ↦ 12288 * (β ^ 4 * wsum w U ^ 3 * defect q U))
      (law M β) :=
    integrable β (continuous_const.mul
      ((continuous_const.mul ((wsum_cont w).pow 3)).mul (defect_cont q)))
  refine (integral_mono hi₁ hi₂ hpt).trans ?_
  rw [integral_const_mul]
  have hW := weighted_cube he hm hb hw q
  have hsum0 : 0 ≤ ∑ p, w p := Finset.sum_nonneg fun p _ ↦ hw p
  have h3 : (∑ p, w p) ^ 3 ≤ (6 + 6 * length R ^ 2) ^ 3 := pow_le_pow_left₀ hsum0 hs 3
  have h4 := mul_le_mul_of_nonneg_right h3 fourthBound_nn
  calc 12288 * ∫ U, β ^ 4 * wsum w U ^ 3 * defect q U ∂law M β
      ≤ 12288 * ((6 + 6 * length R ^ 2) ^ 3 * fourthBound) :=
        mul_le_mul_of_nonneg_left (hW.trans h4) (by norm_num)
    _ = curlCost R * fourthBound := by
        unfold curlCost
        ring

/-- After conditioning on the exterior of any ball, the remainder of the curl equation
paired against any component of the chart field has a mean square of the order `β⁻⁴`. -/
theorem conditional_curl (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) {R : ℕ} (j : Fin 3)
    (v x : S) {l k d : Fin 4} (hlk : l ≠ k) (hld : l ≠ d) (hkd : k ≠ d)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M)
    (i : Fin 3) (q : P) (r : ℕ) (z : S) :
    β ^ 2 * (∫ W, (β * average β r z (fun U ↦
      (cycleDiff v j x l k d U - curlQuad v x l k d U j) * field (frame v) i q U) W) ^ 2
        ∂law M β) ≤ 4 * curlCost R * fourthBound := by
  have hF := curl_diff_cont v x l k d j
  have hq := field_cont (frame_cont v) i q
  have hc : Continuous (fun U ↦
      (cycleDiff v j x l k d U - curlQuad v x l k d U j) * field (frame v) i q U) :=
    hF.mul hq
  have ha := avg_square β r z hc 0
  simp only [sub_zero] at ha
  have h₁ : Integrable (fun U ↦ β ^ 4 * ((cycleDiff v j x l k d U -
      curlQuad v x l k d U j) * field (frame v) i q U) ^ 2) (law M β) :=
    integrable β (continuous_const.mul (hc.pow 2))
  have h₂ : Integrable (fun U ↦ β ^ 4 *
      (cycleDiff v j x l k d U - curlQuad v x l k d U j) ^ 2 * defect q U) (law M β) :=
    integrable β ((continuous_const.mul (hF.pow 2)).mul (defect_cont q))
  have hh (U) : β ^ 4 * ((cycleDiff v j x l k d U - curlQuad v x l k d U j) *
      field (frame v) i q U) ^ 2 ≤
      4 * (β ^ 4 * (cycleDiff v j x l k d U - curlQuad v x l k d U j) ^ 2 * defect q U) := by
    rw [mul_pow]
    have h := mul_le_mul_of_nonneg_left (field_square (frame v) i q U)
      (mul_nonneg (pow_nonneg hb.le 4)
        (sq_nonneg (cycleDiff v j x l k d U - curlQuad v x l k d U j)))
    linarith only [h]
  have hm' := integral_mono h₁ (h₂.const_mul 4) hh
  rw [integral_const_mul, integral_const_mul] at hm'
  have e : β ^ 2 * (∫ W, (β * average β r z (fun U ↦
      (cycleDiff v j x l k d U - curlQuad v x l k d U j) * field (frame v) i q U) W) ^ 2
        ∂law M β) = β ^ 4 * ∫ W, (average β r z (fun U ↦
      (cycleDiff v j x l k d U - curlQuad v x l k d U j) * field (frame v) i q U) W) ^ 2
        ∂law M β := by
    simp_rw [mul_pow]
    rw [integral_const_mul]
    ring
  rw [e]
  have h5 := mul_le_mul_of_nonneg_left ha (pow_nonneg hb.le 4)
  have h6 := curl_second_order he hm hb j v x hlk hld hkd hx h q
  linarith [h5, hm', h6]

end
end Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D
