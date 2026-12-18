/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrameOfAFaithfulCarrierAndParamagneticWholeField4D
import Aperanton.MultiscaleUVRGBlockPolymerEngine4D
import Aperanton.LatticeSchwingerO4
import Aperanton.Su2SharpEquipartition4D
import Aperanton.WilsonTimeSymmetries4D
import Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# The slope of the comparison as a paramagnetic term plus a quartic term, and the covariant
# divergence of the gradient of a gauge-invariant function

Namespace `Aperanton.ParamagneticAndQuarticSplitOfTheSlopeAndDivergenceOfInvariantGradients4D`.

Root 1399 gives the frame of a faithful carrier and the count
`∑ (H_para)² = 3 c_R ∑ p, ‖π S_p‖²` of the paramagnetic matrix, `S_p` the sine part of the
matrix of the turn around the square `p` and `π` the projection on the frame. Root 1400 (`MUV7`)
writes the slope of the comparison of the half and the full box as a positive multiple of the
vorticity shift. This module joins the two: the sum of the characters of the squares is split,
at every configuration, into a constant, the paramagnetic energy and a nonnegative remainder,
and the slope of the comparison is the corresponding sum of two differences of means.

## What it proves
* `deficit_eq_half_sin_add_half_cos`: for every unitary matrix `V` of size `d`,
  `d - Re tr V = (1/2) ‖S(V)‖² + (1/2) ‖1 - C(V)‖²`, `S(V) = (V - Vᴴ)/2` and
  `C(V) = (V + Vᴴ)/2`.
* `frobNormSqC_projLie_le`: the projection on a frame does not increase the squared norm.
* `plaqSum_eq_dim_sub_para_sub_quart`: for a faithful carrier and every configuration `g` on
  every box, the sum of the characters of the squares is
  `d · #squares - (1/2) paraEnergy - quartRem`, with
  `paraEnergy = ∑ p, ‖π S_p‖²` and
  `quartRem = (1/2) ∑ p, (‖S_p‖² - ‖π S_p‖²) + (1/2) ∑ p, ‖1 - C_p‖² ≥ 0` (`quartRem_nonneg`).
* `paraEnergy_eq_hessPara`, `deficit_eq_hessPara_add_quartRem`: on a box with every period at
  least `3`, `paraEnergy = (1/(3 c_R)) ∑ (H_para)²`, so
  `d · #squares - ∑ p, χ_p = (1/(6 c_R)) ∑ (H_para)² + quartRem`.
* `defectSlope_eq_paraSlope_add_quartSlope`: the slope of the comparison at the side `L` is
  `paraSlope + quartSlope`, the two differences (full box minus twice the half box) of the means
  of `(1/2) paraEnergy` and of `quartRem`; `paraSlope_eq_hessPara` writes the first, for
  `L ≥ 3`, with `(1/(6 c_R)) ∑ (H_para)²`.
* `vorticityShift_eq_paraSlope_add_quartSlope`: for a compact connected simple Lie group with a
  faithful carrier and a side `N ≥ 2`, the positive multiple `β d / (4 c_K dim)` of the vorticity
  shift of root 1400 is `paraSlope + quartSlope`.
* `mem_lieAlg_of_skew_traceless`: the Lie algebra of a faithful carrier of dimension `2` holds
  every skew `2 × 2` matrix of trace zero.
* `su2_frobNormSqC_one_sub_cosPart`, `quartRem_eq_quarter_sum_sq`, `paraEnergy_of_det_one`: for
  a carrier of dimension `2` whose matrices have determinant `1`,
  `quartRem = (1/4) ∑ p, (2 - χ_p)²` and `paraEnergy = ∑ p, (2 - χ_p² / 2)`, at every
  configuration.
* `defectSlope_of_det_one`, `su2_defectSlope_eq_para_add_quartic`: for such a carrier, and for
  `SU(2)` in its defining representation, the slope of the comparison is the difference of the
  means of `∑ p, (1 - χ_p² / 4)` plus the difference of the means of `(1/4) ∑ p, (2 - χ_p)²`.
* `gaugeTransform4D_siteGauge_expUnitary`: on a box with every period at least `2`, the gauge
  transformation by `exp (t A)` at one site `x` moves a configuration `U` to
  `U · exp (t Y)`, `Y` the field `gaugeDirection U x A`.
* `sum_frobInnerC_gaugeDirection`: `∑ e, ⟨X e, Y e⟩ = ⟨covDiv U X x, A⟩`.
* `frobInnerC_covDiv_eq_zero_of_gaugeInvariant`: if `X` is the gradient of `φ` at `U`
  (`IsLinkGradient`) and `φ` does not change under the gauge transformations `exp (t A)` at the
  site `x`, then `⟨covDiv U X x, A⟩ = 0`.
* `covGaugeFixForm_eq_zero_of_gaugeInvariant`,
  `totalCurlForm_eq_bochner_add_weitzenbock_of_gaugeInvariant`: for a gradient `X` with skew
  values of a function that is invariant under every one-site gauge transformation, the
  gauge-fixing form vanishes, and the curl form of `X` is the Bochner form plus the Weitzenböck
  form.

## What it stands on
Roots 1399 (`carrierFrame`, `wilsonHessMatPara_sq_sum_carrier`), 1400 (`vorticityShift`,
`defectSlope_eq_vorticityShift`), the split `exact_lattice_weitzenbock_bochner_split`, the slope
`Klitys.defectSlope`, and `faithfulCarrier_lieAlg_trace_eq_zero`.
-/

set_option autoImplicit false

namespace Aperanton.ParamagneticAndQuarticSplitOfTheSlopeAndDivergenceOfInvariantGradients4D

open scoped BigOperators Matrix ComplexConjugate
open Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.ParamagneticBlocks
open Aperanton.ParamagneticWholeField
open Aperanton.GeneralSimpleLieParaSplit4D
open Aperanton.ParamagneticWholeFieldOfALieSubalgebraFrame4D
open Aperanton.WeitzenbockSplitAndHaarJacobian4D
open Aperanton.CurlChannelOfTheBoxAndBlockForm4D
open Aperanton.SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D
open Aperanton.WilsonCrossDirection
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.FrameOfAFaithfulCarrierAndParamagneticWholeField4D

noncomputable section

/-! ## Section 1. One unitary matrix -/

section OneMatrix

variable {d : ℕ}

/-- A unitary matrix times its conjugate transpose. -/
theorem unitaryGroup_mul_conjTranspose_eq_one (V : Matrix.unitaryGroup (Fin d) ℂ) :
    V.1 * V.1ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self V

/-- The conjugate transpose of a unitary matrix times the matrix. -/
theorem unitaryGroup_conjTranspose_mul_eq_one (V : Matrix.unitaryGroup (Fin d) ℂ) :
    V.1ᴴ * V.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V

/-- The pairing of the identity with a matrix is the real part of its trace. -/
theorem frobInnerC_one_left (A : Matrix (Fin d) (Fin d) ℂ) :
    frobInnerC (1 : Matrix (Fin d) (Fin d) ℂ) A = (Matrix.trace A).re := by
  unfold frobInnerC
  rw [Matrix.conjTranspose_one, Matrix.one_mul]

/-- The real part of the trace of the identity. -/
theorem trace_one_re : (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re = d := by
  rw [Matrix.trace_one, Fintype.card_fin]
  exact Complex.natCast_re d

/-- The real part of the trace of the conjugate transpose. -/
theorem trace_conjTranspose_re (A : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace Aᴴ).re = (Matrix.trace A).re := by
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- The pairing with the zero matrix. -/
theorem frobInnerC_zero_right (A : Matrix (Fin d) (Fin d) ℂ) : frobInnerC A 0 = 0 := by
  unfold frobInnerC
  rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- The difference of two skew matrices is skew. -/
theorem skew_sub_of_skew {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    (X - Y)ᴴ = -(X - Y) := by
  rw [Matrix.conjTranspose_sub, hX, hY, neg_sub_neg, neg_sub]

/-- The conjugate of a skew matrix by a unitary matrix is skew. -/
theorem skew_conj_of_skew (V : Matrix.unitaryGroup (Fin d) ℂ) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = -X) : (V.1 * X * V.1ᴴ)ᴴ = -(V.1 * X * V.1ᴴ) := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]

/-- The conjugate of a skew matrix by the inverse of a unitary matrix is skew. -/
theorem skew_conj_inv_of_skew (V : Matrix.unitaryGroup (Fin d) ℂ)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) : (V.1ᴴ * X * V.1)ᴴ = -(V.1ᴴ * X * V.1) := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]

/-- The pairing of `X` with `Vᴴ A V` is the pairing of `V X Vᴴ` with `A`. -/
theorem frobInnerC_conj_left (V : Matrix.unitaryGroup (Fin d) ℂ)
    (X A : Matrix (Fin d) (Fin d) ℂ) :
    frobInnerC X (V.1ᴴ * A * V.1) = frobInnerC (V.1 * X * V.1ᴴ) A := by
  have h := frobInnerC_conj_unitary V X (V.1ᴴ * A * V.1)
  have e : V.1 * (V.1ᴴ * A * V.1) * V.1ᴴ = A := by
    simp only [Matrix.mul_assoc]
    rw [unitaryGroup_mul_conjTranspose_eq_one V, Matrix.mul_one, ← Matrix.mul_assoc,
      unitaryGroup_mul_conjTranspose_eq_one V, Matrix.one_mul]
  rw [e] at h
  exact h.symm

/-- **THE DEFICIT OF A UNITARY MATRIX.** For every unitary matrix `V` of size `d`:
    `d - Re tr V` is half the squared norm of the sine part `(V - Vᴴ)/2` plus half the squared
    norm of `1 - (V + Vᴴ)/2`. -/
theorem deficit_eq_half_sin_add_half_cos (V : Matrix.unitaryGroup (Fin d) ℂ) :
    (d : ℝ) - (Matrix.trace V.1).re =
      1 / 2 * frobNormSqC (unitarySinPart V.1) +
        1 / 2 * frobNormSqC (1 - unitaryCosPart V.1) := by
  have hAA : frobInnerC V.1 V.1 = d := by
    unfold frobInnerC
    rw [unitaryGroup_conjTranspose_mul_eq_one V, trace_one_re]
  have hBB : frobInnerC V.1ᴴ V.1ᴴ = d := by
    unfold frobInnerC
    rw [Matrix.conjTranspose_conjTranspose, unitaryGroup_mul_conjTranspose_eq_one V,
      trace_one_re]
  have h11 : frobInnerC (1 : Matrix (Fin d) (Fin d) ℂ) 1 = d := by
    rw [frobInnerC_one_left, trace_one_re]
  have h1A : frobInnerC 1 V.1 = (Matrix.trace V.1).re := frobInnerC_one_left _
  have h1B : frobInnerC 1 V.1ᴴ = (Matrix.trace V.1).re := by
    rw [frobInnerC_one_left, trace_conjTranspose_re]
  have hA1 : frobInnerC V.1 1 = (Matrix.trace V.1).re := by
    rw [frobInnerC_symm, h1A]
  have hB1 : frobInnerC V.1ᴴ 1 = (Matrix.trace V.1).re := by
    rw [frobInnerC_symm, h1B]
  unfold frobNormSqC unitarySinPart unitaryCosPart
  simp only [frobInnerC_sub_left, frobInnerC_sub_right, frobInnerC_smul_left,
    frobInnerC_smul_right, frobInnerC_add_left, frobInnerC_add_right, hAA, hBB, h11, h1A, h1B,
    hA1, hB1]
  ring

/-- **The projection on a frame does not increase the squared norm.** -/
theorem frobNormSqC_projLie_le {m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R)
    (S : Matrix (Fin d) (Fin d) ℂ) : frobNormSqC (projLie F S) ≤ frobNormSqC S := by
  have hspan : ∃ v : Fin m → ℝ, projLie F S = ∑ c : Fin m, (v c : ℂ) • F.T c :=
    ⟨fun c ↦ frobInnerC (F.T c) S, rfl⟩
  have h1 : frobInnerC (projLie F S) S = frobInnerC (projLie F S) (projLie F S) :=
    frobInnerC_eq_projLie F hspan S
  have h2 := frobNormSqC_nonneg (S - projLie F S)
  unfold frobNormSqC at h2 ⊢
  rw [frobInnerC_sub_left, frobInnerC_sub_right, frobInnerC_sub_right,
    frobInnerC_symm S (projLie F S), h1] at h2
  linarith

end OneMatrix

/-! ## Section 2. Matrices of size two -/

section SizeTwo

/-- The cosine part of a `2 × 2` unitary matrix of determinant `1` is a real multiple of the
    identity. -/
theorem su2_one_sub_cosPart (V : Matrix.unitaryGroup (Fin 2) ℂ) (hdet : V.1.det = 1) :
    1 - unitaryCosPart V.1 =
      ((1 - (V.1 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨h11, h01⟩ := Aperanton.Su2SharpEquipartition4D.qShape_of_unitary_det_one
    (unitaryGroup_mul_conjTranspose_eq_one V) hdet
  have hcos : ∀ i j : Fin 2, unitaryCosPart V.1 i j =
      ((1 / 2 : ℝ) : ℂ) * (V.1 i j + (starRingEnd ℂ) (V.1 j i)) := by
    intro i j
    unfold unitaryCosPart
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      Complex.star_def]
  have hz : (starRingEnd ℂ) (V.1 0 0) + V.1 0 0 = ((2 * (V.1 0 0).re : ℝ) : ℂ) := by
    rw [add_comm]
    exact Complex.add_conj _
  refine Matrix.ext fun i j ↦ ?_
  revert i j
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
  · rw [Matrix.sub_apply, hcos, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Complex.add_conj]
    push_cast
    ring
  · rw [Matrix.sub_apply, hcos, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), h01, neg_add_cancel]
    ring
  · rw [Matrix.sub_apply, hcos, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), h01, map_neg, Complex.conj_conj,
      add_neg_cancel]
    ring
  · rw [Matrix.sub_apply, hcos, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, h11,
      Complex.conj_conj, hz]
    push_cast
    ring

/-- **The cosine defect of a `2 × 2` unitary matrix of determinant `1`**:
    `‖1 - (V + Vᴴ)/2‖² = (2 - Re tr V)² / 2`. -/
theorem su2_frobNormSqC_one_sub_cosPart (V : Matrix.unitaryGroup (Fin 2) ℂ)
    (hdet : V.1.det = 1) :
    frobNormSqC (1 - unitaryCosPart V.1) = (2 - (Matrix.trace V.1).re) ^ 2 / 2 := by
  obtain ⟨h11, _⟩ := Aperanton.Su2SharpEquipartition4D.qShape_of_unitary_det_one
    (unitaryGroup_mul_conjTranspose_eq_one V) hdet
  have htr : (Matrix.trace V.1).re = 2 * (V.1 0 0).re := by
    rw [Matrix.trace_fin_two, h11, Complex.add_re, Complex.conj_re]
    ring
  have h2 : frobInnerC (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 2 := by
    rw [frobInnerC_one_left, trace_one_re]
    norm_num
  rw [su2_one_sub_cosPart V hdet, htr]
  unfold frobNormSqC
  rw [frobInnerC_smul_left, frobInnerC_smul_right, h2]
  ring

/-- The sine part of a `2 × 2` unitary matrix of determinant `1` has trace zero. -/
theorem trace_unitarySinPart_of_det_one (V : Matrix.unitaryGroup (Fin 2) ℂ)
    (hdet : V.1.det = 1) : Matrix.trace (unitarySinPart V.1) = 0 := by
  obtain ⟨h11, _⟩ := Aperanton.Su2SharpEquipartition4D.qShape_of_unitary_det_one
    (unitaryGroup_mul_conjTranspose_eq_one V) hdet
  unfold unitarySinPart
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, Matrix.trace_fin_two, h11,
    star_add, Complex.star_def, Complex.conj_conj,
    add_comm ((starRingEnd ℂ) (V.1 0 0)) (V.1 0 0), sub_self, smul_zero]

/-- A skew `2 × 2` matrix of trace zero whose entry `(0, 0)` has imaginary part zero and whose
    entry `(0, 1)` is zero is the zero matrix. -/
theorem eq_zero_of_skew_traceless_of_coords {X : Matrix (Fin 2) (Fin 2) ℂ} (hsk : Xᴴ = -X)
    (htr : Matrix.trace X = 0) (h00 : (X 0 0).im = 0) (h01 : X 0 1 = 0) : X = 0 := by
  have e00 : X 0 0 = 0 := by
    have h := congrFun (congrFun hsk 0) 0
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    have hr := congrArg Complex.re h
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at hr
    refine Complex.ext ?_ ?_
    · rw [Complex.zero_re]
      linarith
    · rw [Complex.zero_im]
      exact h00
  have e10 : X 1 0 = 0 := by
    have h := congrFun (congrFun hsk 1) 0
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply, h01, star_zero] at h
    exact neg_eq_zero.mp h.symm
  have e11 : X 1 1 = 0 := by
    rw [Matrix.trace_fin_two, e00, zero_add] at htr
    exact htr
  refine Matrix.ext fun i j ↦ ?_
  revert i j
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
  · exact e00
  · exact h01
  · exact e10
  · exact e11

/-- Three real coordinates of a `2 × 2` complex matrix: the imaginary part of the entry
    `(0, 0)` and the real and the imaginary part of the entry `(0, 1)`. -/
def su2Coords : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun X := ((X 0 0).im, (X 0 1).re, (X 0 1).im)
  map_add' X Y := by simp
  map_smul' r X := by simp

/-- The three coordinates of a matrix. -/
theorem su2Coords_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    su2Coords X = ((X 0 0).im, (X 0 1).re, (X 0 1).im) := rfl

/-- A skew `2 × 2` matrix of trace zero whose three coordinates vanish is the zero matrix. -/
theorem eq_zero_of_skew_traceless_of_su2Coords {X : Matrix (Fin 2) (Fin 2) ℂ} (hsk : Xᴴ = -X)
    (htr : Matrix.trace X = 0) (h : su2Coords X = 0) : X = 0 := by
  rw [su2Coords_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at h
  exact eq_zero_of_skew_traceless_of_coords hsk htr h.1 (Complex.ext h.2.1 h.2.2)

end SizeTwo

/-! ## Section 3. The characters of the squares of a faithful carrier -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} {N : Fin 4 → ℕ}

/-- The sine part of the matrix of the turn around the square `p`. -/
def plaqSin (C : FaithfulGaugeCarrier G d) (g : Link4D N → G) (p : Plaquette4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  unitarySinPart (repToUnitaryHom C.rep (plaquetteHolonomy4D g p)).1

/-- The identity less the cosine part of the matrix of the turn around the square `p`. -/
def plaqCosDefect (C : FaithfulGaugeCarrier G d) (g : Link4D N → G) (p : Plaquette4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  1 - unitaryCosPart (repToUnitaryHom C.rep (plaquetteHolonomy4D g p)).1

/-- The paramagnetic energy: the sum over the squares of the squared norm of the projection of
    the sine part on the frame of the carrier. -/
def paraEnergy [∀ μ, NeZero (N μ)] (C : FaithfulGaugeCarrier G d) (g : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, frobNormSqC (projLie (carrierFrame C) (plaqSin C g p))

/-- The quartic remainder: half the part of the sine parts off the frame, plus half the squared
    norms of the cosine defects. -/
def quartRem [∀ μ, NeZero (N μ)] (C : FaithfulGaugeCarrier G d) (g : Link4D N → G) : ℝ :=
  1 / 2 * ∑ p : Plaquette4D N,
      (frobNormSqC (plaqSin C g p) - frobNormSqC (projLie (carrierFrame C) (plaqSin C g p))) +
    1 / 2 * ∑ p : Plaquette4D N, frobNormSqC (plaqCosDefect C g p)

/-- The quartic remainder is nonnegative. -/
theorem quartRem_nonneg [∀ μ, NeZero (N μ)] (C : FaithfulGaugeCarrier G d)
    (g : Link4D N → G) : 0 ≤ quartRem C g := by
  unfold quartRem
  have h1 : 0 ≤ ∑ p : Plaquette4D N,
      (frobNormSqC (plaqSin C g p) -
        frobNormSqC (projLie (carrierFrame C) (plaqSin C g p))) :=
    Finset.sum_nonneg fun p _ ↦ sub_nonneg.mpr (frobNormSqC_projLie_le _ _)
  have h2 : 0 ≤ ∑ p : Plaquette4D N, frobNormSqC (plaqCosDefect C g p) :=
    Finset.sum_nonneg fun p _ ↦ frobNormSqC_nonneg _
  linarith

/-- The character of an element of the group, by the sine part and the cosine defect of its
    matrix. -/
theorem wilsonPlaq_eq_dim_sub (C : FaithfulGaugeCarrier G d) (h : G) :
    C.wilsonPlaq h = (d : ℝ) -
      (1 / 2 * frobNormSqC (unitarySinPart (repToUnitaryHom C.rep h).1) +
        1 / 2 * frobNormSqC (1 - unitaryCosPart (repToUnitaryHom C.rep h).1)) := by
  have h1 := deficit_eq_half_sin_add_half_cos (repToUnitaryHom C.rep h)
  have e : C.wilsonPlaq h = (Matrix.trace (repToUnitaryHom C.rep h).1).re := rfl
  rw [e]
  linarith

/-- **THE SUM OF THE CHARACTERS OF THE SQUARES.** For a faithful carrier and every configuration
    on every box: the sum of the characters of the squares is `d` times the number of squares,
    less half the paramagnetic energy, less the quartic remainder. -/
theorem plaqSum_eq_dim_sub_para_sub_quart [∀ μ, NeZero (N μ)] (C : FaithfulGaugeCarrier G d)
    (g : Link4D N → G) :
    Aperanton.Klitys.plaqSum C.wilsonPlaq g =
      (d : ℝ) * (Fintype.card (Plaquette4D N) : ℝ) - 1 / 2 * paraEnergy C g - quartRem C g := by
  have hp : ∀ p : Plaquette4D N, C.wilsonPlaq (plaquetteHolonomy4D g p) =
      (d : ℝ) - (1 / 2 * frobNormSqC (plaqSin C g p) +
        1 / 2 * frobNormSqC (plaqCosDefect C g p)) := fun p ↦ wilsonPlaq_eq_dim_sub C _
  have hsum : (∑ p : Plaquette4D N, C.wilsonPlaq (plaquetteHolonomy4D g p)) =
      ∑ p : Plaquette4D N, ((d : ℝ) - (1 / 2 * frobNormSqC (plaqSin C g p) +
        1 / 2 * frobNormSqC (plaqCosDefect C g p))) := Finset.sum_congr rfl fun p _ ↦ hp p
  unfold Aperanton.Klitys.plaqSum
  rw [hsum]
  unfold paraEnergy quartRem
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- **The paramagnetic energy is the square sum of the paramagnetic matrix**, on a box with
    every period at least `3`: `paraEnergy = (1/(3 c_R)) ∑ (H_para)²`. -/
theorem paraEnergy_eq_hessPara [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    (C : FaithfulGaugeCarrier G d) (g : Link4D N → G) :
    paraEnergy C g = 1 / (3 * C.c_R) *
      ∑ i, ∑ j, (wilsonHessMatPara (carrierField C g) (carrierFrame C).T i j) ^ 2 := by
  have hne : (3 * C.c_R) ≠ 0 := by
    have := C.hc_R_pos
    positivity
  rw [wilsonHessMatPara_sq_sum_carrier hN C g, one_div, ← mul_assoc, inv_mul_cancel₀ hne,
    one_mul]
  rfl

/-- **THE DEFICIT AS A PARAMAGNETIC TERM PLUS A QUARTIC TERM.** For a faithful carrier and every
    configuration on a box with every period at least `3`: `d` times the number of squares less
    the sum of the characters is `(1/(6 c_R)) ∑ (H_para)²` plus the quartic remainder. -/
theorem deficit_eq_hessPara_add_quartRem [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    (C : FaithfulGaugeCarrier G d) (g : Link4D N → G) :
    (d : ℝ) * (Fintype.card (Plaquette4D N) : ℝ) - Aperanton.Klitys.plaqSum C.wilsonPlaq g =
      1 / (6 * C.c_R) *
        ∑ i, ∑ j, (wilsonHessMatPara (carrierField C g) (carrierFrame C).T i j) ^ 2 +
      quartRem C g := by
  rw [plaqSum_eq_dim_sub_para_sub_quart C g, paraEnergy_eq_hessPara hN C g]
  ring

/-- The projection on the frame of the carrier fixes the matrices of its Lie algebra. -/
theorem projLie_carrierFrame_of_mem (C : FaithfulGaugeCarrier G d)
    {S : Matrix (Fin d) (Fin d) ℂ} (hS : S ∈ C.lieAlg) : projLie (carrierFrame C) S = S := by
  have h := carrierBasis_span C ⟨S, hS⟩
  refine Eq.trans ?_ h.symm
  unfold GeneralSimpleLieParaSplit4D.projLie linComb
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [real_smul_eq_complex_smul]
  rfl

/-- **THE LIE ALGEBRA OF A FAITHFUL CARRIER OF DIMENSION `2`** holds every skew `2 × 2` matrix of
    trace zero: its members are skew and of trace zero, three real coordinates part such
    matrices, and its dimension is at least `3`. -/
theorem mem_lieAlg_of_skew_traceless (C : FaithfulGaugeCarrier G 2)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hsk : Sᴴ = -S) (htr : Matrix.trace S = 0) :
    S ∈ C.lieAlg := by
  have htr0 : ∀ w : C.lieAlg, Matrix.trace w.1 = 0 := fun w ↦
    Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D.faithfulCarrier_lieAlg_trace_eq_zero
      C w.2
  have hinj : Function.Injective (su2Coords.domRestrict C.lieAlg) := by
    refine (injective_iff_map_eq_zero (su2Coords.domRestrict C.lieAlg)).mpr fun w hw ↦ ?_
    exact Subtype.ext
      (eq_zero_of_skew_traceless_of_su2Coords (C.hLie_skew w.1 w.2) (htr0 w) hw)
  have h3 : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have hle : Module.finrank ℝ C.lieAlg ≤ 3 :=
    (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq h3
  have heq : Module.finrank ℝ C.lieAlg = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    rw [h3]
    exact le_antisymm hle C.hLie_dim
  have hsurj : Function.Surjective (su2Coords.domRestrict C.lieAlg) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
  obtain ⟨w, hw⟩ := hsurj (su2Coords S)
  have hdiff : w.1 - S = 0 := by
    refine eq_zero_of_skew_traceless_of_su2Coords ?_ ?_ ?_
    · exact skew_sub_of_skew (C.hLie_skew w.1 w.2) hsk
    · rw [Matrix.trace_sub, htr0 w, htr, sub_zero]
    · rw [map_sub]
      exact sub_eq_zero.mpr hw
  rw [← sub_eq_zero.mp hdiff]
  exact w.2

/-- For a carrier of dimension `2` whose matrices have determinant `1`, the sine part of the
    matrix of the turn around every square lies in the Lie algebra of the carrier. -/
theorem plaqSin_mem_lieAlg_of_det_one (C : FaithfulGaugeCarrier G 2)
    (hdet : ∀ h : G, (C.rep.ρ h).det = 1) (g : Link4D N → G) (p : Plaquette4D N) :
    plaqSin C g p ∈ C.lieAlg :=
  mem_lieAlg_of_skew_traceless C (unitarySinPart_isSkew _)
    (trace_unitarySinPart_of_det_one (repToUnitaryHom C.rep (plaquetteHolonomy4D g p))
      (hdet _))

/-- **THE QUARTIC REMAINDER OF A CARRIER OF DIMENSION `2` WITH MATRICES OF DETERMINANT `1`**, at
    every configuration: `quartRem = (1/4) ∑ p, (2 - χ_p)²`. -/
theorem quartRem_eq_quarter_sum_sq [∀ μ, NeZero (N μ)] (C : FaithfulGaugeCarrier G 2)
    (hdet : ∀ h : G, (C.rep.ρ h).det = 1) (g : Link4D N → G) :
    quartRem C g =
      1 / 4 * ∑ p : Plaquette4D N, (2 - C.wilsonPlaq (plaquetteHolonomy4D g p)) ^ 2 := by
  have hp : ∀ p : Plaquette4D N, frobNormSqC (plaqCosDefect C g p) =
      (2 - C.wilsonPlaq (plaquetteHolonomy4D g p)) ^ 2 / 2 := fun p ↦
    su2_frobNormSqC_one_sub_cosPart (repToUnitaryHom C.rep (plaquetteHolonomy4D g p))
      (hdet _)
  have hsum : (∑ p : Plaquette4D N, frobNormSqC (plaqCosDefect C g p)) =
      (∑ p : Plaquette4D N, (2 - C.wilsonPlaq (plaquetteHolonomy4D g p)) ^ 2) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ ↦ hp p
  have h0 : ∑ p : Plaquette4D N,
      (frobNormSqC (plaqSin C g p) -
        frobNormSqC (projLie (carrierFrame C) (plaqSin C g p))) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      rw [projLie_carrierFrame_of_mem C (plaqSin_mem_lieAlg_of_det_one C hdet g p), sub_self]
  unfold quartRem
  rw [hsum, h0]
  ring

/-- **THE PARAMAGNETIC ENERGY OF A CARRIER OF DIMENSION `2` WITH MATRICES OF DETERMINANT `1`**,
    at every configuration: `paraEnergy = ∑ p, (2 - χ_p² / 2)`. -/
theorem paraEnergy_of_det_one [∀ μ, NeZero (N μ)] (C : FaithfulGaugeCarrier G 2)
    (hdet : ∀ h : G, (C.rep.ρ h).det = 1) (g : Link4D N → G) :
    paraEnergy C g =
      ∑ p : Plaquette4D N, (2 - C.wilsonPlaq (plaquetteHolonomy4D g p) ^ 2 / 2) := by
  unfold paraEnergy
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [projLie_carrierFrame_of_mem C (plaqSin_mem_lieAlg_of_det_one C hdet g p)]
  have h1 := wilsonPlaq_eq_dim_sub C (plaquetteHolonomy4D g p)
  have h2 := su2_frobNormSqC_one_sub_cosPart
    (repToUnitaryHom C.rep (plaquetteHolonomy4D g p)) (hdet _)
  have e : (Matrix.trace (repToUnitaryHom C.rep (plaquetteHolonomy4D g p)).1).re =
      C.wilsonPlaq (plaquetteHolonomy4D g p) := rfl
  rw [h2, e] at h1
  push_cast at h1
  unfold plaqSin
  linarith

end Carrier

/-! ## Section 4. Continuity in the configuration -/

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}

/-- The pairing of two continuous families of matrices is continuous. -/
theorem continuous_frobInnerC {X : Type*} [TopologicalSpace X]
    {f g : X → Matrix (Fin d) (Fin d) ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ frobInnerC (f x) (g x) := by
  unfold frobInnerC
  exact Complex.continuous_re.comp ((hf.matrix_conjTranspose.matrix_mul hg).matrix_trace)

/-- The projection on a frame of a continuous family of matrices is continuous. -/
theorem continuous_projLie {m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R) {X : Type*}
    [TopologicalSpace X] {f : X → Matrix (Fin d) (Fin d) ℂ} (hf : Continuous f) :
    Continuous fun x ↦ projLie F (f x) := by
  unfold GeneralSimpleLieParaSplit4D.projLie
  refine continuous_finsetSum _ fun c _ ↦ ?_
  have h1 : Continuous fun x ↦ frobInnerC (F.T c) (f x) :=
    continuous_frobInnerC (f := fun _ ↦ F.T c) continuous_const hf
  exact (Complex.continuous_ofReal.comp h1).smul continuous_const

/-- The matrix of the turn around a square is continuous in the configuration. -/
theorem continuous_repMatrix {N : Fin 4 → ℕ} (C : FaithfulGaugeCarrier G d)
    (p : Plaquette4D N) :
    Continuous fun g : Link4D N → G ↦ C.rep.ρ (plaquetteHolonomy4D g p) :=
  continuous_matrix fun i j ↦ (C.rep.ρ_cont i j).comp (continuous_plaquetteHolonomy4D G p)

/-- The sine part of the matrix of the turn around a square is continuous. -/
theorem continuous_plaqSin {N : Fin 4 → ℕ} (C : FaithfulGaugeCarrier G d)
    (p : Plaquette4D N) : Continuous fun g : Link4D N → G ↦ plaqSin C g p := by
  have h := continuous_repMatrix C p
  have h2 : Continuous fun g : Link4D N → G ↦
      C.rep.ρ (plaquetteHolonomy4D g p) - (C.rep.ρ (plaquetteHolonomy4D g p))ᴴ :=
    h.sub h.matrix_conjTranspose
  unfold plaqSin unitarySinPart
  exact h2.const_smul ((1 / 2 : ℝ) : ℂ)

/-- The cosine defect of the matrix of the turn around a square is continuous. -/
theorem continuous_plaqCosDefect {N : Fin 4 → ℕ} (C : FaithfulGaugeCarrier G d)
    (p : Plaquette4D N) : Continuous fun g : Link4D N → G ↦ plaqCosDefect C g p := by
  have h := continuous_repMatrix C p
  have h2 : Continuous fun g : Link4D N → G ↦
      C.rep.ρ (plaquetteHolonomy4D g p) + (C.rep.ρ (plaquetteHolonomy4D g p))ᴴ :=
    h.add h.matrix_conjTranspose
  unfold plaqCosDefect unitaryCosPart
  exact continuous_const.sub (h2.const_smul ((1 / 2 : ℝ) : ℂ))

/-- The paramagnetic energy is continuous in the configuration. -/
theorem continuous_paraEnergy {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (C : FaithfulGaugeCarrier G d) : Continuous fun g : Link4D N → G ↦ paraEnergy C g := by
  unfold paraEnergy frobNormSqC
  exact continuous_finsetSum _ fun p _ ↦
    continuous_frobInnerC (continuous_projLie _ (continuous_plaqSin C p))
      (continuous_projLie _ (continuous_plaqSin C p))

/-- The quartic remainder is continuous in the configuration. -/
theorem continuous_quartRem {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (C : FaithfulGaugeCarrier G d) : Continuous fun g : Link4D N → G ↦ quartRem C g := by
  unfold quartRem frobNormSqC
  exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    (continuous_frobInnerC (continuous_plaqSin C p) (continuous_plaqSin C p)).sub
      (continuous_frobInnerC (continuous_projLie _ (continuous_plaqSin C p))
        (continuous_projLie _ (continuous_plaqSin C p))))).add
    (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      continuous_frobInnerC (continuous_plaqCosDefect C p) (continuous_plaqCosDefect C p)))

end Continuity

/-! ## Section 5. The slope of the comparison -/

section Slope

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- The paramagnetic part of the slope of the comparison at the side `L`: the mean of half the
    paramagnetic energy on the full box less twice its mean on the half box. -/
def paraSlope (C : FaithfulGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  ymExpect4D G C.wilsonPlaq β (boxFull4D L) (fun g ↦ 1 / 2 * paraEnergy C g) -
    2 * ymExpect4D G C.wilsonPlaq β (boxHalf4D L) (fun g ↦ 1 / 2 * paraEnergy C g)

/-- The quartic part of the slope of the comparison at the side `L`: the mean of the quartic
    remainder on the full box less twice its mean on the half box. -/
def quartSlope (C : FaithfulGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  ymExpect4D G C.wilsonPlaq β (boxFull4D L) (fun g ↦ quartRem C g) -
    2 * ymExpect4D G C.wilsonPlaq β (boxHalf4D L) (fun g ↦ quartRem C g)

/-- The full box has twice the squares of the half box. -/
theorem card_plaquette4D_boxFull_eq_two_mul (L : ℕ) [NeZero L] :
    (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) =
      2 * (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ) := by
  rw [card_plaquette4D_full, card_plaquette4D_half]
  push_cast
  ring

/-- The mean of the sum of the characters of the squares on a box. -/
theorem ymExpect4D_plaqSum_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (C : FaithfulGaugeCarrier G d) (β : ℝ) :
    ymExpect4D G C.wilsonPlaq β N (Aperanton.Klitys.plaqSum C.wilsonPlaq) =
      (d : ℝ) * (Fintype.card (Plaquette4D N) : ℝ) -
        ymExpect4D G C.wilsonPlaq β N (fun g ↦ 1 / 2 * paraEnergy C g) -
        ymExpect4D G C.wilsonPlaq β N (fun g ↦ quartRem C g) := by
  have hs : Continuous C.wilsonPlaq := C.continuous_wilsonPlaq
  have h1 : Continuous fun g : Link4D N → G ↦ 1 / 2 * paraEnergy C g :=
    continuous_const.mul (continuous_paraEnergy C)
  have h2 : Continuous fun g : Link4D N → G ↦ quartRem C g := continuous_quartRem C
  have hc : Continuous fun _ : Link4D N → G ↦
      (d : ℝ) * (Fintype.card (Plaquette4D N) : ℝ) := continuous_const
  have h3 : Continuous fun g : Link4D N → G ↦
      (d : ℝ) * (Fintype.card (Plaquette4D N) : ℝ) - 1 / 2 * paraEnergy C g := hc.sub h1
  have hfun : (Aperanton.Klitys.plaqSum C.wilsonPlaq : (Link4D N → G) → ℝ) = fun g ↦
      ((d : ℝ) * (Fintype.card (Plaquette4D N) : ℝ) - 1 / 2 * paraEnergy C g) -
        quartRem C g := funext fun g ↦ plaqSum_eq_dim_sub_para_sub_quart C g
  rw [hfun, Aperanton.Peristrophe.ymExpect4D_sub hs β h3 h2,
    Aperanton.Peristrophe.ymExpect4D_sub hs β hc h1,
    Aperanton.Peristrophe.ymExpect4D_const hs β]

/-- **THE SLOPE OF THE COMPARISON AS A PARAMAGNETIC TERM PLUS A QUARTIC TERM.** For a faithful
    carrier, every coupling and every side: the slope of the comparison of the half and the full
    box is `paraSlope + quartSlope`. -/
theorem defectSlope_eq_paraSlope_add_quartSlope (C : FaithfulGaugeCarrier G d) (β : ℝ)
    (L : ℕ) [NeZero L] :
    Aperanton.Klitys.defectSlope C.wilsonPlaq β L = paraSlope C β L + quartSlope C β L := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hcard := card_plaquette4D_boxFull_eq_two_mul L
  unfold Aperanton.Klitys.defectSlope paraSlope quartSlope
  rw [Aperanton.Klitys.meanActionHalf_of_pos C.wilsonPlaq β hL,
    Aperanton.Klitys.meanActionFull_of_pos C.wilsonPlaq β hL, ymExpect4D_plaqSum_eq C β,
    ymExpect4D_plaqSum_eq C β, hcard]
  ring

/-- **The paramagnetic part of the slope, by the paramagnetic matrix**, for a side `L ≥ 3`. -/
theorem paraSlope_eq_hessPara (C : FaithfulGaugeCarrier G d) (β : ℝ) {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) :
    paraSlope C β L = 1 / (6 * C.c_R) *
      (ymExpect4D G C.wilsonPlaq β (boxFull4D L) (fun g ↦
          ∑ i, ∑ j, (wilsonHessMatPara (carrierField C g) (carrierFrame C).T i j) ^ 2) -
        2 * ymExpect4D G C.wilsonPlaq β (boxHalf4D L) (fun g ↦
          ∑ i, ∑ j, (wilsonHessMatPara (carrierField C g) (carrierFrame C).T i j) ^ 2)) := by
  have hNf : ∀ μ : Fin 4, 3 ≤ boxFull4D L μ := by
    intro μ
    fin_cases μ <;> simp [boxFull4D] <;> omega
  have hNh : ∀ μ : Fin 4, 3 ≤ boxHalf4D L μ := by
    intro μ
    fin_cases μ <;> simp [boxHalf4D] <;> omega
  have ef : (fun g : Link4D (boxFull4D L) → G ↦ 1 / 2 * paraEnergy C g) = fun g ↦
      1 / (6 * C.c_R) *
        ∑ i, ∑ j, (wilsonHessMatPara (carrierField C g) (carrierFrame C).T i j) ^ 2 :=
    funext fun g ↦ by
      rw [paraEnergy_eq_hessPara hNf C g]
      ring
  have eh : (fun g : Link4D (boxHalf4D L) → G ↦ 1 / 2 * paraEnergy C g) = fun g ↦
      1 / (6 * C.c_R) *
        ∑ i, ∑ j, (wilsonHessMatPara (carrierField C g) (carrierFrame C).T i j) ^ 2 :=
    funext fun g ↦ by
      rw [paraEnergy_eq_hessPara hNh C g]
      ring
  unfold paraSlope
  rw [ef, eh, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  ring

/-- **THE VORTICITY SHIFT AS A PARAMAGNETIC TERM PLUS A QUARTIC TERM.** For a compact connected
    simple Lie group with a faithful carrier, a side `N ≥ 2` and every coupling: the multiple
    `β d / (4 c_K dim)` of the vorticity shift of root 1400 is `paraSlope + quartSlope` of the
    faithful carrier of the group. -/
theorem vorticityShift_eq_paraSlope_add_quartSlope
    (L : IsCompactConnectedSimpleLieGroup G) (hf : Function.Injective L.carrier.rep.ρ)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (β : ℝ) :
    β * (L.repDim : ℝ) /
        (4 * killingRatio L * (Aperanton.KillingBasisForceIdentity4D.lieDim L : ℝ)) *
        Aperanton.MultiscaleUVRGBlockPolymerEngine4D.vorticityShift L β N =
      paraSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hf) β N +
        quartSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hf) β N := by
  have h1 := Aperanton.MultiscaleUVRGBlockPolymerEngine4D.defectSlope_eq_vorticityShift L hN β
  have h2 := defectSlope_eq_paraSlope_add_quartSlope
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hf) β N
  exact h1.symm.trans h2

/-- **THE SLOPE OF THE COMPARISON FOR A CARRIER OF DIMENSION `2` WITH MATRICES OF DETERMINANT
    `1`.** For every coupling and every side: the slope is the mean of `∑ p, (1 - χ_p² / 4)` on
    the full box less twice its mean on the half box, plus the mean of
    `(1/4) ∑ p, (2 - χ_p)²` on the full box less twice its mean on the half box. -/
theorem defectSlope_of_det_one (C : FaithfulGaugeCarrier G 2)
    (hdet : ∀ h : G, (C.rep.ρ h).det = 1) (β : ℝ) (L : ℕ) [NeZero L] :
    Aperanton.Klitys.defectSlope C.wilsonPlaq β L =
      (ymExpect4D G C.wilsonPlaq β (boxFull4D L) (fun g ↦
          ∑ p : Plaquette4D (boxFull4D L),
            (1 - C.wilsonPlaq (plaquetteHolonomy4D g p) ^ 2 / 4)) -
        2 * ymExpect4D G C.wilsonPlaq β (boxHalf4D L) (fun g ↦
          ∑ p : Plaquette4D (boxHalf4D L),
            (1 - C.wilsonPlaq (plaquetteHolonomy4D g p) ^ 2 / 4))) +
      (ymExpect4D G C.wilsonPlaq β (boxFull4D L) (fun g ↦
          1 / 4 * ∑ p : Plaquette4D (boxFull4D L),
            (2 - C.wilsonPlaq (plaquetteHolonomy4D g p)) ^ 2) -
        2 * ymExpect4D G C.wilsonPlaq β (boxHalf4D L) (fun g ↦
          1 / 4 * ∑ p : Plaquette4D (boxHalf4D L),
            (2 - C.wilsonPlaq (plaquetteHolonomy4D g p)) ^ 2)) := by
  have hpara : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      (fun g : Link4D N → G ↦ 1 / 2 * paraEnergy C g) = fun g ↦
        ∑ p : Plaquette4D N, (1 - C.wilsonPlaq (plaquetteHolonomy4D g p) ^ 2 / 4) := by
    intro N _
    funext g
    rw [paraEnergy_of_det_one C hdet g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hquart : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      (fun g : Link4D N → G ↦ quartRem C g) = fun g ↦
        1 / 4 * ∑ p : Plaquette4D N, (2 - C.wilsonPlaq (plaquetteHolonomy4D g p)) ^ 2 := by
    intro N _
    funext g
    exact quartRem_eq_quarter_sum_sq C hdet g
  rw [defectSlope_eq_paraSlope_add_quartSlope C β L]
  unfold paraSlope quartSlope
  rw [hpara (boxFull4D L), hpara (boxHalf4D L), hquart (boxFull4D L), hquart (boxHalf4D L)]

/-- **THE SLOPE OF THE COMPARISON OF `SU(2)`.** For `SU(2)` in its defining representation, every
    coupling and every side, with `χ_p` the trace of the turn around the square `p`: the slope
    of the comparison is the mean of `∑ p, (1 - χ_p² / 4)` on the full box less twice its mean on
    the half box, plus the mean of `(1/4) ∑ p, (2 - χ_p)²` on the full box less twice its mean
    on the half box. -/
theorem su2_defectSlope_eq_para_add_quartic (β : ℝ) (L : ℕ) [NeZero L] :
    Aperanton.Klitys.defectSlope (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β L =
      (ymExpect4D (Aperanton.SUNCompactSimpleLieGroup4D.SUNGroup 2)
          (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (boxFull4D L) (fun g ↦
          ∑ p : Plaquette4D (boxFull4D L),
            (1 - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (plaquetteHolonomy4D g p) ^ 2
              / 4)) -
        2 * ymExpect4D (Aperanton.SUNCompactSimpleLieGroup4D.SUNGroup 2)
          (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (boxHalf4D L) (fun g ↦
          ∑ p : Plaquette4D (boxHalf4D L),
            (1 - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (plaquetteHolonomy4D g p) ^ 2
              / 4))) +
      (ymExpect4D (Aperanton.SUNCompactSimpleLieGroup4D.SUNGroup 2)
          (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (boxFull4D L) (fun g ↦
          1 / 4 * ∑ p : Plaquette4D (boxFull4D L),
            (2 - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (plaquetteHolonomy4D g p)) ^ 2) -
        2 * ymExpect4D (Aperanton.SUNCompactSimpleLieGroup4D.SUNGroup 2)
          (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (boxHalf4D L) (fun g ↦
          1 / 4 * ∑ p : Plaquette4D (boxHalf4D L),
            (2 - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (plaquetteHolonomy4D g p)) ^ 2)) :=
  defectSlope_of_det_one (sunFaithfulGaugeCarrier 2 le_rfl)
    (fun h ↦ Aperanton.SUNCompactSimpleLieGroup4D.sun_det h) β L

end Slope

/-! ## Section 6. A gauge transformation at one site as a motion of the links -/

section Directions

variable {N : Fin 4 → ℕ} {d : ℕ}

/-- The gauge transformation that is `W` at the site `x` and `1` at the other sites. -/
def siteGauge (x : Site4D N) (W : Matrix.unitaryGroup (Fin d) ℂ) :
    Site4D N → Matrix.unitaryGroup (Fin d) ℂ :=
  fun y ↦ if y = x then W else 1

/-- The direction, in the right trivialisation, of the gauge transformations `exp (t A)` at the
    site `x`: `U(e)ᴴ A U(e)` on the links that leave `x`, `-A` on the links that arrive at `x`. -/
def gaugeDirection (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (x : Site4D N)
    (A : Matrix (Fin d) (Fin d) ℂ) : Link4D N → Matrix (Fin d) (Fin d) ℂ :=
  fun e ↦ (if e.1 = x then (U e).1ᴴ * A * (U e).1 else 0) -
    (if shiftSite4D e.1 e.2 = x then A else 0)

/-- The direction of a gauge transformation by a skew matrix has skew values. -/
theorem gaugeDirection_skew (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (x : Site4D N)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) (e : Link4D N) :
    (gaugeDirection U x A e)ᴴ = -gaugeDirection U x A e := by
  unfold gaugeDirection
  refine skew_sub_of_skew ?_ ?_
  · by_cases h : e.1 = x
    · rw [ite_eq_left h]
      exact skew_conj_inv_of_skew (U e) hA
    · rw [ite_eq_right h, Matrix.conjTranspose_zero, neg_zero]
  · by_cases h : shiftSite4D e.1 e.2 = x
    · rw [ite_eq_left h]
      exact hA
    · rw [ite_eq_right h, Matrix.conjTranspose_zero, neg_zero]

/-- On a box with every period at least `2`, a step along a direction leaves the site. -/
theorem shiftSite4D_ne_self (hN : ∀ μ, 2 ≤ N μ) (y : Site4D N) (μ : Fin 4) :
    shiftSite4D y μ ≠ y := by
  intro h
  have h1 := congrFun h μ
  unfold shiftSite4D at h1
  rw [Function.update_self] at h1
  have : Fact (1 < N μ) := ⟨hN μ⟩
  exact one_ne_zero (add_eq_left.mp h1)

/-- **THE GAUGE TRANSFORMATION AT ONE SITE AS A MOTION OF THE LINKS.** On a box with every period
    at least `2`: the gauge transformation by `exp (t A)` at the site `x` takes the configuration
    `U` to `U · exp (t Y)`, `Y = gaugeDirection U x A`. -/
theorem gaugeTransform4D_siteGauge_expUnitary (hN : ∀ μ, 2 ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (x : Site4D N)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) (t : ℝ) :
    gaugeTransform4D (siteGauge x (expUnitary (t • A) (skew_real_smul t hA))) U =
      rightExpLinkField U (gaugeDirection U x A) (gaugeDirection_skew U x hA) t := by
  funext e
  have hUU : (U e).1 * (U e).1ᴴ = 1 := unitaryGroup_mul_conjTranspose_eq_one (U e)
  have hUU' : (U e).1ᴴ * (U e).1 = 1 := unitaryGroup_conjTranspose_mul_eq_one (U e)
  unfold gaugeTransform4D rightExpLinkField siteGauge
  by_cases h1 : e.1 = x
  · have h2 : shiftSite4D e.1 e.2 ≠ x := fun h ↦
      shiftSite4D_ne_self hN e.1 e.2 (h.trans h1.symm)
    have hY : gaugeDirection U x A e = (U e).1ᴴ * A * (U e).1 := by
      unfold gaugeDirection
      rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
    have hsm : t • ((U e).1ᴴ * A * (U e).1) = (U e).1ᴴ * (t • A) * (U e).1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have hconj := exp_conj_unitary_ecwh (U e) ((U e).1ᴴ * (t • A) * (U e).1)
    have e1 : (U e).1 * ((U e).1ᴴ * (t • A) * (U e).1) * (U e).1ᴴ = t • A := by
      simp only [Matrix.mul_assoc]
      rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [e1] at hconj
    have key : NormedSpace.exp (t • A) * (U e).1 =
        (U e).1 * NormedSpace.exp ((U e).1ᴴ * (t • A) * (U e).1) := by
      rw [hconj, Matrix.mul_assoc ((U e).1 * NormedSpace.exp ((U e).1ᴴ * (t • A) * (U e).1))
        (U e).1ᴴ (U e).1, hUU', Matrix.mul_one]
    rw [ite_eq_left h1, ite_eq_right h2, inv_one, mul_one]
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, expUnitary_val, expUnitary_val, hY, hsm]
    exact key
  · by_cases h2 : shiftSite4D e.1 e.2 = x
    · have hY : gaugeDirection U x A e = -A := by
        unfold gaugeDirection
        rw [ite_eq_right h1, ite_eq_left h2, zero_sub]
      rw [ite_eq_right h1, ite_eq_left h2, one_mul,
        ← expUnitary_neg (t • A) (skew_real_smul t hA)]
      apply Subtype.ext
      rw [Submonoid.coe_mul, Submonoid.coe_mul, expUnitary_val, expUnitary_val, hY, smul_neg]
    · have hY : gaugeDirection U x A e = 0 := by
        unfold gaugeDirection
        rw [ite_eq_right h1, ite_eq_right h2, sub_zero]
      rw [ite_eq_right h1, ite_eq_right h2, one_mul, inv_one, mul_one]
      apply Subtype.ext
      rw [Submonoid.coe_mul, expUnitary_val, hY, smul_zero, NormedSpace.exp_zero,
        Matrix.mul_one]

end Directions

/-! ## Section 7. The covariant divergence of the gradient of a gauge-invariant function -/

section Divergence

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}

/-- `X` is the gradient of `φ` at `U`: along every field `Y` with skew values, the derivative at
    `0` of `t ↦ φ (U · exp (t Y))` is `∑ e, ⟨X e, Y e⟩`. -/
def IsLinkGradient (φ : (Link4D N → Matrix.unitaryGroup (Fin d) ℂ) → ℝ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ e, (Y e)ᴴ = -Y e),
    HasDerivAt (fun t : ℝ ↦ φ (rightExpLinkField U Y hY t)) (∑ e, frobInnerC (X e) (Y e)) 0

/-- The field that arrives at `x` along `α` is the field of the link from `x - e_α`. -/
theorem incomingField_eq (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (α : Fin 4) :
    incomingField U X x α = X (stepBwd x α, α) := by
  have h := incomingField_stepFwd U X (stepBwd x α) α
  rwa [stepFwd_stepBwd] at h

/-- **THE PAIRING WITH THE DIRECTION OF A GAUGE TRANSFORMATION IS THE PAIRING OF THE COVARIANT
    DIVERGENCE.** For every field `X` of matrices on the links, every site `x` and every matrix
    `A`: `∑ e, ⟨X e, gaugeDirection U x A e⟩ = ⟨covDiv U X x, A⟩`. -/
theorem sum_frobInnerC_gaugeDirection (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∑ e : Link4D N, frobInnerC (X e) (gaugeDirection U x A e) =
      frobInnerC (covDiv U X x) A := by
  have hterm : ∀ e : Link4D N, frobInnerC (X e) (gaugeDirection U x A e) =
      (if e.1 = x then frobInnerC (Xtilde U X e) A else 0) -
        (if shiftSite4D e.1 e.2 = x then frobInnerC (X e) A else 0) := by
    intro e
    unfold gaugeDirection
    rw [frobInnerC_sub_right]
    congr 1
    · by_cases h : e.1 = x
      · rw [ite_eq_left h, ite_eq_left h, frobInnerC_conj_left]
        rfl
      · rw [ite_eq_right h, ite_eq_right h, frobInnerC_zero_right]
    · by_cases h : shiftSite4D e.1 e.2 = x
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, frobInnerC_zero_right]
  have hsum0 : (∑ e : Link4D N, frobInnerC (X e) (gaugeDirection U x A e)) =
      ∑ e : Link4D N, ((if e.1 = x then frobInnerC (Xtilde U X e) A else 0) -
        (if shiftSite4D e.1 e.2 = x then frobInnerC (X e) A else 0)) :=
    Finset.sum_congr rfl fun e _ ↦ hterm e
  have h1 : (∑ e : Link4D N, if e.1 = x then frobInnerC (Xtilde U X e) A else 0) =
      ∑ α : Fin 4, frobInnerC (Xtilde U X (x, α)) A := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact (Finset.sum_ite_eq' Finset.univ x
      (fun y ↦ frobInnerC (Xtilde U X (y, α)) A)).trans (ite_eq_left (Finset.mem_univ x))
  have h2 : (∑ e : Link4D N, if shiftSite4D e.1 e.2 = x then frobInnerC (X e) A else 0) =
      ∑ α : Fin 4, frobInnerC (incomingField U X x α) A := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hiff : ∀ y : Site4D N, shiftSite4D y α = x ↔ y = stepBwd x α := fun y ↦
      ⟨fun h ↦ by
        rw [← h]
        exact (stepBwd_stepFwd y α).symm, fun h ↦ by
        rw [h]
        exact stepFwd_stepBwd x α⟩
    have hsum : (∑ y : Site4D N,
        if shiftSite4D y α = x then frobInnerC (X (y, α)) A else 0) =
        ∑ y : Site4D N, if y = stepBwd x α then frobInnerC (X (y, α)) A else 0 :=
      Finset.sum_congr rfl fun y _ ↦ if_congr (hiff y) rfl rfl
    rw [incomingField_eq]
    exact hsum.trans ((Finset.sum_ite_eq' Finset.univ (stepBwd x α)
      (fun y ↦ frobInnerC (X (y, α)) A)).trans (ite_eq_left (Finset.mem_univ _)))
  rw [hsum0, Finset.sum_sub_distrib, h1, h2]
  unfold covDiv
  rw [frobInnerC_sum_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [frobInnerC_sub_left]

/-- **THE COVARIANT DIVERGENCE OF THE GRADIENT OF A GAUGE-INVARIANT FUNCTION.** On a box with
    every period at least `2`: if `X` is the gradient of `φ` at `U` and `φ` does not change under
    the gauge transformations `exp (t A)` at the site `x`, `A` skew, then the covariant
    divergence of `X` at `x` is orthogonal to `A`. No gauge is fixed. -/
theorem frobInnerC_covDiv_eq_zero_of_gaugeInvariant (hN : ∀ μ, 2 ≤ N μ)
    {φ : (Link4D N → Matrix.unitaryGroup (Fin d) ℂ) → ℝ}
    {U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ} {X : Link4D N → Matrix (Fin d) (Fin d) ℂ}
    (hgrad : IsLinkGradient φ U X) (x : Site4D N) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᴴ = -A)
    (hinv : ∀ t : ℝ,
      φ (gaugeTransform4D (siteGauge x (expUnitary (t • A) (skew_real_smul t hA))) U) = φ U) :
    frobInnerC (covDiv U X x) A = 0 := by
  have h := hgrad (gaugeDirection U x A) (gaugeDirection_skew U x hA)
  have hconst : (fun t : ℝ ↦
      φ (rightExpLinkField U (gaugeDirection U x A) (gaugeDirection_skew U x hA) t)) =
        fun _ ↦ φ U := by
    funext t
    rw [← gaugeTransform4D_siteGauge_expUnitary hN U x hA t]
    exact hinv t
  rw [hconst, sum_frobInnerC_gaugeDirection] at h
  exact h.unique (hasDerivAt_const 0 (φ U))

/-- The covariant divergence of a field with skew values is skew. -/
theorem covDiv_skew (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    {X : Link4D N → Matrix (Fin d) (Fin d) ℂ} (hX : ∀ e, (X e)ᴴ = -X e) (x : Site4D N) :
    (covDiv U X x)ᴴ = -covDiv U X x := by
  unfold covDiv
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [incomingField_eq]
  exact skew_sub_of_skew (skew_conj_of_skew (U (x, α)) (hX (x, α))) (hX (stepBwd x α, α))

/-- **THE GAUGE-FIXING FORM OF THE GRADIENT OF A GAUGE-INVARIANT FUNCTION VANISHES.** On a box
    with every period at least `2`: if `X`, with skew values, is the gradient of `φ` at `U`, and
    `φ` does not change under the gauge transformations `exp (t A)` at any one site, for every
    skew `A`, then the covariant divergence of `X` is orthogonal to itself at every site: the
    gauge-fixing form of `X` is zero. -/
theorem covGaugeFixForm_eq_zero_of_gaugeInvariant (hN : ∀ μ, 2 ≤ N μ)
    {φ : (Link4D N → Matrix.unitaryGroup (Fin d) ℂ) → ℝ}
    {U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ} {X : Link4D N → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ e, (X e)ᴴ = -X e) (hgrad : IsLinkGradient φ U X)
    (hinv : ∀ (x : Site4D N) (A : Matrix (Fin d) (Fin d) ℂ) (hA : Aᴴ = -A) (t : ℝ),
      φ (gaugeTransform4D (siteGauge x (expUnitary (t • A) (skew_real_smul t hA))) U) = φ U) :
    covGaugeFixForm U X = 0 := by
  unfold covGaugeFixForm
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hskew : (covDiv U X x)ᴴ = -covDiv U X x := covDiv_skew U hX x
  exact frobInnerC_covDiv_eq_zero_of_gaugeInvariant hN hgrad x hskew (hinv x _ hskew)

/-- **THE CURL FORM OF THE GRADIENT OF A GAUGE-INVARIANT FUNCTION** is the Bochner form plus the
    Weitzenböck form: the gauge-fixing term of the split of the curl channel is zero. -/
theorem totalCurlForm_eq_bochner_add_weitzenbock_of_gaugeInvariant (hN : ∀ μ, 2 ≤ N μ)
    {φ : (Link4D N → Matrix.unitaryGroup (Fin d) ℂ) → ℝ}
    {U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ} {X : Link4D N → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ e, (X e)ᴴ = -X e) (hgrad : IsLinkGradient φ U X)
    (hinv : ∀ (x : Site4D N) (A : Matrix (Fin d) (Fin d) ℂ) (hA : Aᴴ = -A) (t : ℝ),
      φ (gaugeTransform4D (siteGauge x (expUnitary (t • A) (skew_real_smul t hA))) U) = φ U) :
    totalCurlForm U X = bochnerForm U X + weitzenbockForm U X := by
  have h := exact_lattice_weitzenbock_bochner_split U X
  rw [covGaugeFixForm_eq_zero_of_gaugeInvariant hN hX hgrad hinv, add_zero] at h
  exact h

end Divergence

end

end Aperanton.ParamagneticAndQuarticSplitOfTheSlopeAndDivergenceOfInvariantGradients4D
