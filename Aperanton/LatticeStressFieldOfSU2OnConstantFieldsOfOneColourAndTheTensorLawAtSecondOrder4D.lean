/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LatticeStressFieldWithTheSignOfItsDiagonalComponentsChanged4D

/-!
# The lattice stress field of SU(2) on constant fields of one colour, and the law of a tensor at
the second order

Namespace `Aperanton.StressFieldOnConstantFieldsOfOneColour4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The lattice stress field `plaqStressTensorField` with `curvBilinear`, `cubePlanePlaqAvg` and
`orientedCornerPlaq_eq_of_const_comm` (root 383); the field with the sign of its diagonal
components changed, `plaqStressTensorFieldCov`, with `stressDiagSign` and
`plaqStressTensorField_self_eq` (root 2577); the carrier `su2GaugeCarrier` of SU(2) and the cubic
torus `cube4 L`.

## What it proves

1. `dgl θ`, the diagonal member `diag (exp (i θ), exp (-i θ))` of SU(2): `dgl_mul`, `dgl_inv`,
   `dgl_zero`, `wilsonPlaq_dgl` (its character is `2 cos θ`), `curvBilinear_dgl` (the bilinear
   of two diagonal members is `4 sin x sin y`).
2. `linConf a`, THE CONFIGURATION OF A CONSTANT FIELD OF ONE COLOUR: the link `(y, ν)` is `dgl`
   of the sum of the `a κ ν` over the axes `κ` with `y κ ≠ 0`. On a torus of a side at least 2
   every corner plaquette of the cube at `0` in the plane `(μ, ν)` is `dgl (fld a μ ν)`, with
   `fld a μ ν = a μ ν - a ν μ` (`orientedCornerPlaq_linConf`).
3. THE EXACT VALUES at the cube at `0`: the plane average is `cos (fld a μ ν)`
   (`cubePlanePlaqAvg_linConf`); off the diagonal the field is
   `(1/2) ∑ α, sin (fld a μ α) * sin (fld a ν α)` (`plaqStressTensorField_linConf_of_ne`); on
   the diagonal it is `(1/2) ∑ α β, sin² (fld a α β / 2) - 2 ∑ α, sin² (fld a μ α / 2)`
   (`plaqStressTensorField_linConf_self`, `plaqStressTensorField_linConf_self_sin`).
4. THE SECOND ORDER, with the potential `t a` and `t → 0`, `t ≠ 0`. The field as defined over
   `t²` tends to `stressDiagSign μ ν * ((1/2) * stressOfField (fld a) μ ν)`
   (`tendsto_plaqStressTensorField_linConf`); the field with the sign changed over `t²` tends to
   `(1/2) * stressOfField (fld a) μ ν` at all sixteen components
   (`tendsto_plaqStressTensorFieldCov_linConf`). Here
   `stressOfField f μ ν = ∑ α, f μ α * f ν α - (1/4) δ μ ν ∑ α β, f α β ^ 2`.
5. THE LAW OF A TENSOR. `stressMat F = F Fᵀ - (1/4) tr (F Fᵀ)` is `stressOfField` as a matrix
   (`stressMat_apply`), and `stressMat (R F Rᵀ) = R (stressMat F) Rᵀ` for every orthogonal `R`
   (`stressMat_conj`). So the second order of the field with the sign changed,
   `secondOrderSignChanged A`, turns as a tensor under EVERY orthogonal `R`
   (`secondOrderSignChanged_conj`, `tendsto_plaqStressTensorFieldCov_turned`).
6. THE FIELD AS DEFINED DOES NOT KEEP THAT LAW. `secondOrderAsDefined A` is the matrix of its
   second order (`tendsto_plaqStressTensorField_matrix`). At the potential `pot13` (the one
   entry `(1, 3)`) and the turn `turn34` in the plane `(1, 2)` (cosine `3/5`, sine `4/5`) the
   entry `(1, 2)` of the second order at the turned potential is `6/25`
   (`secondOrderAsDefined_turned_apply`) and that of the turned matrix is `-6/25`
   (`turned_secondOrderAsDefined_apply`); `secondOrderAsDefined_turn_ne`,
   `exists_turn_secondOrderAsDefined_ne`.

## The row

Root 383 proves the laws of the field under the 384 signed permutations of the axes; these carry
a diagonal component to a diagonal component, so they hold for either sign of the diagonal. Root
2577 defines the field with the sign of the diagonal changed and says in its header that no
statement of the kernel says that either field is a tensor. The count by hand and the two
programs on that sign are `hand_20261210b/proofplan_1219/hb/tower_1224/CLAUSES.md`, section 24,
and `hand_20261210b/proofplan_1219/tb/stress_1225/`. Here the second order is a statement of
the kernel on the constant fields of one colour.

## The constants

The one constant `1/2` at all sixteen components of the field with the sign changed is
`1 / (4 d)` at `d = 2` times the `4` of the field `f σ₃` (its three colour components squared
sum to `4 f²`). The turn `turn34` has rational entries; a turn by 45 degrees would do as well.

## The controls

At the potential `shearPot` (`π / 2` at the entries `(0, 2)` and `(1, 2)`) the component
`(0, 1)` is `1/2` (`plaqStressTensorField_linConf_shearPot`): the value of the witness
`plaqStressTensorField_su2ShearWitnessConfig` of root 383, whose links on the cube at `0` are
those of this member. The signed permutations are among the orthogonal matrices of statement 5.
Statement 6 is the control of statement 5: with the sign of the diagonal as defined the same
law fails at an explicit turn.

## What it does not hold

No statement on a measure, on a limit of the lattice spacing, on fields of several colours, or
on the target (root 391) and the tower (root 473), whose pins it does not change.

## The field it works towards

`hPin_stress2pp` of the target (root 391) and the stress row of the channel observable of a
tower (root 473): which lattice field has sixteen components with one sign against one symmetric
tensor at the second order.

## The proofs

Statement 2: the plaquette of a face of the cube is `dgl` of the difference of two shifts of
the potential, and `orientedCornerPlaq_eq_of_const_comm` of root 383 carries it to the sixteen
corners, the links commuting with a diagonal member. Statement 4: the slope of the sine at `0`.
Statement 5: `Rᵀ R = 1` and the cyclic law of the trace. Statement 6: the general law of
statement 5 brings the turned potential to the tensor of `pot13`, a diagonal matrix.
-/

set_option autoImplicit false

open Filter Topology Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGroup4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LatticeStressFieldDiagonalSignChanged4D

namespace Aperanton.StressFieldOnConstantFieldsOfOneColour4D

noncomputable section

/-! ## 1. The diagonal members of SU(2) -/

lemma normSq_exp_mul_I_add_zero (θ : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) + Complex.normSq (0 : ℂ) = 1 := by
  rw [Complex.normSq_zero, add_zero, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    one_pow]

/-- The diagonal member `diag (exp (i θ), exp (-i θ))` of SU(2). -/
def dgl (θ : ℝ) : SU2Group :=
  su2OfPair (Complex.exp ((θ : ℂ) * Complex.I)) 0 (normSq_exp_mul_I_add_zero θ)

lemma dgl_val (θ : ℝ) :
    ((dgl θ).1.1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.exp ((θ : ℂ) * Complex.I), 0; 0, Complex.exp (-((θ : ℂ) * Complex.I))] := by
  have h1 : star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  unfold dgl
  rw [su2OfPair_val, h1, star_zero, neg_zero]

lemma dgl_mul (x y : ℝ) : dgl x * dgl y = dgl (x + y) := by
  have e1 : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp (-((x : ℂ) * Complex.I)) * Complex.exp (-((y : ℂ) * Complex.I)) =
      Complex.exp (-(((x + y : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [su2_ext_iff, su2_coe_mul, dgl_val, dgl_val, dgl_val, matrix_mul_fin2]
  simp only [mul_zero, zero_mul, add_zero, zero_add, e1, e2]

lemma dgl_zero : dgl 0 = 1 := by
  rw [su2_ext_iff, dgl_val, su2_coe_one, matrix_one_fin2]
  simp

lemma dgl_inv (x : ℝ) : (dgl x)⁻¹ = dgl (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [dgl_mul, add_neg_cancel, dgl_zero]

/-- A diagonal member commutes with a diagonal member. -/
lemma dgl_conj (x y : ℝ) : (dgl x)⁻¹ * dgl y * dgl x = dgl y := by
  rw [dgl_inv, dgl_mul, dgl_mul]
  congr 1
  ring

/-- The character of a diagonal member. -/
lemma wilsonPlaq_dgl (θ : ℝ) : su2GaugeCarrier.wilsonPlaq (dgl θ) = 2 * Real.cos θ := by
  change (Matrix.trace ((dgl θ).1.1 : Matrix (Fin 2) (Fin 2) ℂ)).re = 2 * Real.cos θ
  have h : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [dgl_val, Matrix.trace_fin_two_of, Complex.add_re, Complex.exp_ofReal_mul_I_re, h,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

lemma wilsonPlaq_one_eq_two : su2GaugeCarrier.wilsonPlaq 1 = 2 := by
  rw [← dgl_zero, wilsonPlaq_dgl, Real.cos_zero, mul_one]

/-- **THE BILINEAR OF TWO DIAGONAL MEMBERS** is `4 sin x sin y`. -/
lemma curvBilinear_dgl (x y : ℝ) :
    curvBilinear su2GaugeCarrier.wilsonPlaq (dgl x) (dgl y) =
      4 * (Real.sin x * Real.sin y) := by
  unfold curvBilinear
  rw [dgl_inv, dgl_mul, dgl_mul, wilsonPlaq_dgl, wilsonPlaq_dgl, Real.cos_add, Real.cos_add,
    Real.cos_neg, Real.sin_neg]
  ring

/-! ## 2. The configuration of a constant field of one colour -/

/-- The field of the potential `a`. -/
def fld (a : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := a μ ν - a ν μ

lemma fld_self (a : Fin 4 → Fin 4 → ℝ) (μ : Fin 4) : fld a μ μ = 0 := by
  unfold fld
  exact sub_self _

lemma fld_smul (t : ℝ) (a : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    fld (fun κ ν' ↦ t * a κ ν') μ ν = t * fld a μ ν := by
  change t * a μ ν - t * a ν μ = t * (a μ ν - a ν μ)
  ring

/-- The angle of the link `(y, ν)`: the sum of the `a κ ν` over the axes `κ` with `y κ ≠ 0`. -/
def linAngle {L : ℕ} (a : Fin 4 → Fin 4 → ℝ) (e : Link4D (cube4 L)) : ℝ :=
  ∑ κ : Fin 4, if e.1 κ = 0 then 0 else a κ e.2

/-- **THE CONFIGURATION OF A CONSTANT FIELD OF ONE COLOUR.** -/
def linConf {L : ℕ} (a : Fin 4 → Fin 4 → ℝ) (e : Link4D (cube4 L)) : SU2Group :=
  dgl (linAngle a e)

lemma one_ne_zero_zmod_cube4 {L : ℕ} (hL : 2 ≤ L) (μ : Fin 4) :
    (1 : ZMod (cube4 L μ)) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  change (1 : ZMod L) ≠ 0
  exact one_ne_zero

lemma cubeShiftSite_zero_apply_of_false {L : ℕ} (η : Fin 4 → Bool) {μ : Fin 4}
    (h : η μ = false) : cubeShiftSite (0 : Site4D (cube4 L)) η μ = 0 := by
  rw [cubeShiftSite_apply, h]
  simp

/-- One step along the axis `μ` from a site with `y μ = 0` adds `a μ ν` to the angle. -/
lemma linAngle_shift {L : ℕ} (hL : 2 ≤ L) (a : Fin 4 → Fin 4 → ℝ) (y : Site4D (cube4 L))
    (μ ν : Fin 4) (hy : y μ = 0) :
    linAngle a (shiftSite4D y μ, ν) = linAngle a (y, ν) + a μ ν := by
  have h1 := one_ne_zero_zmod_cube4 hL μ
  have h : ∀ κ : Fin 4, (if shiftSite4D y μ κ = 0 then (0 : ℝ) else a κ ν) =
      (if y κ = 0 then (0 : ℝ) else a κ ν) + if μ = κ then a μ ν else 0 := by
    intro κ
    by_cases hκ : μ = κ
    · rw [← hκ]
      have e : shiftSite4D y μ μ = y μ + 1 := by
        unfold shiftSite4D
        rw [Function.update_self]
      rw [e, hy, zero_add, ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl, zero_add]
    · have e : shiftSite4D y μ κ = y κ := by
        unfold shiftSite4D
        rw [Function.update_of_ne (Ne.symm hκ)]
      rw [e, ite_eq_right hκ, add_zero]
  unfold linAngle
  dsimp only
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The plaquette of a face of the cube at `0`. -/
lemma plaquetteHolonomy4D_linConf {L : ℕ} (hL : 2 ≤ L) (a : Fin 4 → Fin 4 → ℝ)
    {μ ν : Fin 4} (hab : μ < ν) (η : Fin 4 → Bool) (hμ : η μ = false) (hν : η ν = false) :
    plaquetteHolonomy4D (linConf (L := L) a) (cubeShiftSite 0 η, ⟨(μ, ν), hab⟩) =
      dgl (fld a μ ν) := by
  have h1 := linAngle_shift hL a (cubeShiftSite (0 : Site4D (cube4 L)) η) μ ν
    (cubeShiftSite_zero_apply_of_false η hμ)
  have h2 := linAngle_shift hL a (cubeShiftSite (0 : Site4D (cube4 L)) η) ν μ
    (cubeShiftSite_zero_apply_of_false η hν)
  unfold plaquetteHolonomy4D linConf
  dsimp only
  rw [dgl_inv, dgl_inv, dgl_mul, dgl_mul, dgl_mul, h1, h2]
  unfold fld
  congr 1
  ring

lemma orientedCornerPlaq_linConf_of_lt {L : ℕ} (hL : 2 ≤ L) (a : Fin 4 → Fin 4 → ℝ)
    {μ ν : Fin 4} (hab : μ < ν) (ε : Fin 4 → Bool) :
    orientedCornerPlaq (linConf (L := L) a) 0 ε μ ν = dgl (fld a μ ν) :=
  orientedCornerPlaq_eq_of_const_comm (linConf (L := L) a) 0 hab (dgl (fld a μ ν))
    (fun η hμ hν ↦ plaquetteHolonomy4D_linConf hL a hab η hμ hν)
    (fun e ↦ dgl_conj (linAngle a e) (fld a μ ν)) ε

/-- **EVERY CORNER PLAQUETTE OF THE CUBE AT `0`** in the plane `(μ, ν)` is the diagonal member of
the angle `fld a μ ν`. -/
theorem orientedCornerPlaq_linConf {L : ℕ} (hL : 2 ≤ L) (a : Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) (ε : Fin 4 → Bool) :
    orientedCornerPlaq (linConf (L := L) a) 0 ε μ ν = dgl (fld a μ ν) := by
  rcases lt_trichotomy μ ν with h | h | h
  · exact orientedCornerPlaq_linConf_of_lt hL a h ε
  · subst h
    rw [orientedCornerPlaq_self, fld_self, dgl_zero]
  · rw [orientedCornerPlaq_swap, orientedCornerPlaq_linConf_of_lt hL a h ε, dgl_inv]
    congr 1
    unfold fld
    ring

/-! ## 3. The exact values at the cube at `0` -/

lemma card_corners : Fintype.card (Fin 4 → Bool) = 16 := by decide

/-- **THE PLANE AVERAGE** is the cosine of the field. -/
theorem cubePlanePlaqAvg_linConf {L : ℕ} (hL : 2 ≤ L) (a : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    cubePlanePlaqAvg su2GaugeCarrier.wilsonPlaq (0 : Site4D (cube4 L)) (linConf a) μ ν =
      if μ = ν then 0 else Real.cos (fld a μ ν) := by
  unfold cubePlanePlaqAvg
  by_cases h : μ = ν
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    simp_rw [orientedCornerPlaq_linConf hL a μ ν, wilsonPlaq_dgl]
    rw [Finset.sum_const, Finset.card_univ, card_corners, wilsonPlaq_one_eq_two, nsmul_eq_mul]
    push_cast
    ring

/-- **THE FIELD OFF THE DIAGONAL**: half the sum over the third axis of the product of two
sines. -/
theorem plaqStressTensorField_linConf_of_ne {L : ℕ} (hL : 2 ≤ L) (a : Fin 4 → Fin 4 → ℝ)
    {μ ν : Fin 4} (h : μ ≠ ν) :
    plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν (0 : Site4D (cube4 L)) (linConf a) =
      (1 / 2) * ∑ α : Fin 4, Real.sin (fld a μ α) * Real.sin (fld a ν α) := by
  unfold plaqStressTensorField
  rw [ite_eq_right h]
  simp_rw [orientedCornerPlaq_linConf hL a, curvBilinear_dgl]
  rw [Finset.sum_const, Finset.card_univ, card_corners, wilsonPlaq_one_eq_two, nsmul_eq_mul,
    ← Finset.mul_sum]
  push_cast
  ring

/-- **THE FIELD ON THE DIAGONAL**, in the plane averages. -/
theorem plaqStressTensorField_linConf_self {L : ℕ} (hL : 2 ≤ L) (a : Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) :
    plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ μ (0 : Site4D (cube4 L)) (linConf a) =
      (∑ α : Fin 4, if μ = α then 0 else Real.cos (fld a μ α)) -
        (1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, if α = β then 0 else Real.cos (fld a α β) := by
  rw [plaqStressTensorField_self_eq]
  simp_rw [cubePlanePlaqAvg_linConf hL a]

lemma cos_eq_one_sub_two_sin_half_sq (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have h1 : Real.cos x = Real.cos (2 * (x / 2)) := by
    congr 1
    ring
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  rw [h1, Real.cos_two_mul]
  linarith

lemma sum_ite_ne (μ : Fin 4) : ∑ α : Fin 4, (if μ = α then (0 : ℝ) else 1) = 3 := by
  have h : ∀ α : Fin 4, (if μ = α then (0 : ℝ) else 1) = 1 - if μ = α then 1 else 0 := by
    intro α
    split_ifs <;> norm_num
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ μ), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

lemma sum_sum_ite_ne : ∑ α : Fin 4, ∑ β : Fin 4, (if α = β then (0 : ℝ) else 1) = 12 := by
  simp_rw [sum_ite_ne]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **THE FIELD ON THE DIAGONAL**, in the squares of the sines of the half angles. -/
theorem plaqStressTensorField_linConf_self_sin {L : ℕ} (hL : 2 ≤ L) (a : Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) :
    plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ μ (0 : Site4D (cube4 L)) (linConf a) =
      (1 / 2) * (∑ α : Fin 4, ∑ β : Fin 4, Real.sin (fld a α β / 2) ^ 2) -
        2 * ∑ α : Fin 4, Real.sin (fld a μ α / 2) ^ 2 := by
  have h1 : ∀ α β : Fin 4, (if α = β then (0 : ℝ) else Real.cos (fld a α β)) =
      (if α = β then (0 : ℝ) else 1) - 2 * Real.sin (fld a α β / 2) ^ 2 := by
    intro α β
    by_cases h : α = β
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, fld_self]
      simp
    · rw [ite_eq_right h, ite_eq_right h]
      exact cos_eq_one_sub_two_sin_half_sq _
  rw [plaqStressTensorField_linConf_self hL a μ]
  simp_rw [h1, Finset.sum_sub_distrib, sum_sum_ite_ne, sum_ite_ne, ← Finset.mul_sum]
  ring

/-! ## 4. The second order -/

/-- The slope of the sine at `0`. -/
lemma tendsto_sin_mul_div (x : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sin (t * x) / t) (𝓝[≠] 0) (𝓝 x) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (t * x)) (Real.cos (0 * x) * (1 * x)) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const x).sin
  have hx : Real.cos (0 * x) * (1 * x) = x := by simp
  rw [hx] at hd
  have hs := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have he : ∀ t : ℝ, t⁻¹ • (Real.sin ((0 + t) * x) - Real.sin (0 * x)) =
      Real.sin (t * x) / t := by
    intro t
    rw [zero_add, zero_mul, Real.sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
  exact hs.congr he

lemma tendsto_sin_mul_sin_div_sq (x y : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sin (t * x) * Real.sin (t * y) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (x * y)) := by
  have h := (tendsto_sin_mul_div x).mul (tendsto_sin_mul_div y)
  have he : ∀ t : ℝ, Real.sin (t * x) / t * (Real.sin (t * y) / t) =
      Real.sin (t * x) * Real.sin (t * y) / t ^ 2 := by
    intro t
    ring
  exact h.congr he

lemma tendsto_sin_half_sq_div_sq (x : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sin (t * x / 2) ^ 2 / t ^ 2) (𝓝[≠] 0) (𝓝 (x ^ 2 / 4)) := by
  have h := tendsto_sin_mul_sin_div_sq (x / 2) (x / 2)
  have he : ∀ t : ℝ, Real.sin (t * (x / 2)) * Real.sin (t * (x / 2)) / t ^ 2 =
      Real.sin (t * x / 2) ^ 2 / t ^ 2 := by
    intro t
    have e : t * (x / 2) = t * x / 2 := by ring
    rw [e]
    ring
  have hl : x / 2 * (x / 2) = x ^ 2 / 4 := by ring
  rw [hl] at h
  exact h.congr he

/-- **THE SECOND ORDER OFF THE DIAGONAL.** -/
theorem tendsto_plaqStressTensorField_linConf_of_ne {L : ℕ} (hL : 2 ≤ L)
    (a : Fin 4 → Fin 4 → ℝ) {μ ν : Fin 4} (h : μ ≠ ν) :
    Tendsto (fun t : ℝ ↦ plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν
        (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * a κ ν') / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((1 / 2) * ∑ α : Fin 4, fld a μ α * fld a ν α)) := by
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun α _ ↦
    tendsto_sin_mul_sin_div_sq (fld a μ α) (fld a ν α)
  have he : ∀ t : ℝ, (1 / 2) * ∑ α : Fin 4,
        Real.sin (t * fld a μ α) * Real.sin (t * fld a ν α) / t ^ 2 =
      plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν
        (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * a κ ν') / t ^ 2 := by
    intro t
    rw [plaqStressTensorField_linConf_of_ne hL _ h]
    simp_rw [fld_smul]
    rw [← Finset.sum_div]
    ring
  exact (hsum.const_mul (1 / 2 : ℝ)).congr he

/-- **THE SECOND ORDER ON THE DIAGONAL**: minus half the diagonal entry of the tensor. -/
theorem tendsto_plaqStressTensorField_linConf_self {L : ℕ} (hL : 2 ≤ L)
    (a : Fin 4 → Fin 4 → ℝ) (μ : Fin 4) :
    Tendsto (fun t : ℝ ↦ plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ μ
        (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * a κ ν') / t ^ 2) (𝓝[≠] 0)
      (𝓝 (-((1 / 2) * ((∑ α : Fin 4, fld a μ α ^ 2) -
        (1 / 4) * ∑ α : Fin 4, ∑ β : Fin 4, fld a α β ^ 2)))) := by
  have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun α _ ↦
    tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun β _ ↦
      tendsto_sin_half_sq_div_sq (fld a α β)
  have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun α _ ↦
    tendsto_sin_half_sq_div_sq (fld a μ α)
  have h3 := (h1.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (2 : ℝ))
  have he : ∀ t : ℝ, (1 / 2) * (∑ α : Fin 4, ∑ β : Fin 4,
          Real.sin (t * fld a α β / 2) ^ 2 / t ^ 2) -
        2 * ∑ α : Fin 4, Real.sin (t * fld a μ α / 2) ^ 2 / t ^ 2 =
      plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ μ
        (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * a κ ν') / t ^ 2 := by
    intro t
    rw [plaqStressTensorField_linConf_self_sin hL _ μ]
    simp_rw [fld_smul, ← Finset.sum_div]
    ring
  have hlim : -((1 / 2) * ((∑ α : Fin 4, fld a μ α ^ 2) -
        (1 / 4) * ∑ α : Fin 4, ∑ β : Fin 4, fld a α β ^ 2)) =
      (1 / 2) * (∑ α : Fin 4, ∑ β : Fin 4, fld a α β ^ 2 / 4) -
        2 * ∑ α : Fin 4, fld a μ α ^ 2 / 4 := by
    simp_rw [← Finset.sum_div]
    ring
  rw [hlim]
  exact h3.congr he

/-- The traceless symmetric tensor of a field `f`:
`∑ α, f μ α * f ν α - (1/4) δ μ ν ∑ α β, f α β ^ 2`. -/
def stressOfField (f : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (∑ α : Fin 4, f μ α * f ν α) -
    if μ = ν then (1 / 4) * ∑ α : Fin 4, ∑ β : Fin 4, f α β ^ 2 else 0

/-- **THE SECOND ORDER OF THE FIELD AS DEFINED**: half the tensor of the field off the diagonal,
MINUS half of it on the diagonal. -/
theorem tendsto_plaqStressTensorField_linConf {L : ℕ} (hL : 2 ≤ L) (a : Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) :
    Tendsto (fun t : ℝ ↦ plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν
        (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * a κ ν') / t ^ 2) (𝓝[≠] 0)
      (𝓝 (stressDiagSign μ ν * ((1 / 2) * stressOfField (fld a) μ ν))) := by
  by_cases h : μ = ν
  · rw [← h]
    have hl : stressDiagSign μ μ * ((1 / 2) * stressOfField (fld a) μ μ) =
        -((1 / 2) * ((∑ α : Fin 4, fld a μ α ^ 2) -
          (1 / 4) * ∑ α : Fin 4, ∑ β : Fin 4, fld a α β ^ 2)) := by
      unfold stressOfField
      rw [stressDiagSign_self, ite_eq_left rfl]
      simp_rw [← sq]
      ring
    rw [hl]
    exact tendsto_plaqStressTensorField_linConf_self hL a μ
  · have hl : stressDiagSign μ ν * ((1 / 2) * stressOfField (fld a) μ ν) =
        (1 / 2) * ∑ α : Fin 4, fld a μ α * fld a ν α := by
      unfold stressOfField
      rw [stressDiagSign_of_ne h, ite_eq_right h]
      ring
    rw [hl]
    exact tendsto_plaqStressTensorField_linConf_of_ne hL a h

/-- **THE SECOND ORDER OF THE FIELD WITH THE SIGN OF ITS DIAGONAL CHANGED**: half the tensor of
the field at all sixteen components. -/
theorem tendsto_plaqStressTensorFieldCov_linConf {L : ℕ} (hL : 2 ≤ L)
    (a : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    Tendsto (fun t : ℝ ↦ plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq μ ν
        (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * a κ ν') / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((1 / 2) * stressOfField (fld a) μ ν)) := by
  have hA := (tendsto_plaqStressTensorField_linConf hL a μ ν).const_mul (stressDiagSign μ ν)
  have he : ∀ t : ℝ, stressDiagSign μ ν *
        (plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν
          (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * a κ ν') / t ^ 2) =
      plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq μ ν
        (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * a κ ν') / t ^ 2 := by
    intro t
    unfold plaqStressTensorFieldCov
    rw [mul_div_assoc]
  have hl : stressDiagSign μ ν * (stressDiagSign μ ν * ((1 / 2) * stressOfField (fld a) μ ν)) =
      (1 / 2) * stressOfField (fld a) μ ν := by
    rw [← mul_assoc, stressDiagSign_mul_self, one_mul]
  rw [hl] at hA
  exact hA.congr he

/-! ## 5. The law of a tensor -/

/-- The tensor of a field as a matrix: `F Fᵀ - (1/4) tr (F Fᵀ)`. -/
def stressMat (F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  F * Fᵀ - ((1 / 4 : ℝ) * Matrix.trace (F * Fᵀ)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

lemma stressMat_apply (F : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    stressMat F μ ν = stressOfField (fun α β ↦ F α β) μ ν := by
  simp only [stressMat, stressOfField, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul]
  by_cases h : μ = ν
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
    simp_rw [← sq]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- **THE LAW OF A TENSOR** for the tensor of a field: a turn of the field turns it. -/
theorem stressMat_conj (R F : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) :
    stressMat (R * F * Rᵀ) = R * stressMat F * Rᵀ := by
  have h1 : R * F * Rᵀ * (R * F * Rᵀ)ᵀ = R * (F * Fᵀ) * Rᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc R * F * Rᵀ * (R * (Fᵀ * Rᵀ)) = R * F * (Rᵀ * R) * (Fᵀ * Rᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = R * (F * Fᵀ) * Rᵀ := by
          rw [hR, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have h2 : Matrix.trace (R * (F * Fᵀ) * Rᵀ) = Matrix.trace (F * Fᵀ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  unfold stressMat
  rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hR']

/-- The field of the turned potential is the turned field. -/
lemma fldMat_conj (R A : Matrix (Fin 4) (Fin 4) ℝ) :
    R * A * Rᵀ - (R * A * Rᵀ)ᵀ = R * (A - Aᵀ) * Rᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub,
    Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

lemma fld_matrix (A : Matrix (Fin 4) (Fin 4) ℝ) :
    fld (fun κ ν' ↦ A κ ν') = fun α β ↦ (A - Aᵀ) α β := by
  funext α β
  simp only [fld, Matrix.sub_apply, Matrix.transpose_apply]

/-- The second order of the field with the sign of its diagonal changed, as a matrix. -/
def secondOrderSignChanged (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • stressMat (A - Aᵀ)

/-- The second order of the field as defined, as a matrix. -/
def secondOrderAsDefined (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦ stressDiagSign μ ν * ((1 / 2) * stressMat (A - Aᵀ) μ ν)

theorem tendsto_plaqStressTensorFieldCov_matrix {L : ℕ} (hL : 2 ≤ L)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    Tendsto (fun t : ℝ ↦ plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq μ ν
        (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * A κ ν') / t ^ 2) (𝓝[≠] 0)
      (𝓝 (secondOrderSignChanged A μ ν)) := by
  have h := tendsto_plaqStressTensorFieldCov_linConf hL (fun κ ν' ↦ A κ ν') μ ν
  have hl : (1 / 2) * stressOfField (fld fun κ ν' ↦ A κ ν') μ ν =
      secondOrderSignChanged A μ ν := by
    unfold secondOrderSignChanged
    rw [Matrix.smul_apply, smul_eq_mul, stressMat_apply, fld_matrix]
  rw [hl] at h
  exact h

theorem tendsto_plaqStressTensorField_matrix {L : ℕ} (hL : 2 ≤ L)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    Tendsto (fun t : ℝ ↦ plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν
        (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * A κ ν') / t ^ 2) (𝓝[≠] 0)
      (𝓝 (secondOrderAsDefined A μ ν)) := by
  have h := tendsto_plaqStressTensorField_linConf hL (fun κ ν' ↦ A κ ν') μ ν
  have hl : stressDiagSign μ ν * ((1 / 2) * stressOfField (fld fun κ ν' ↦ A κ ν') μ ν) =
      secondOrderAsDefined A μ ν := by
    unfold secondOrderAsDefined
    rw [Matrix.of_apply, stressMat_apply, fld_matrix]
  rw [hl] at h
  exact h

/-- **THE SECOND ORDER OF THE FIELD WITH THE SIGN CHANGED TURNS AS A TENSOR** under every
orthogonal matrix. -/
theorem secondOrderSignChanged_conj (R A : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1)
    (hR' : R * Rᵀ = 1) :
    secondOrderSignChanged (R * A * Rᵀ) = R * secondOrderSignChanged A * Rᵀ := by
  unfold secondOrderSignChanged
  rw [fldMat_conj, stressMat_conj R _ hR hR', Matrix.mul_smul, Matrix.smul_mul]

/-- At the turned potential the second order of the field with the sign changed is the turned
matrix. -/
theorem tendsto_plaqStressTensorFieldCov_turned {L : ℕ} (hL : 2 ≤ L)
    (R A : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) (μ ν : Fin 4) :
    Tendsto (fun t : ℝ ↦ plaqStressTensorFieldCov su2GaugeCarrier.wilsonPlaq μ ν
        (0 : Site4D (cube4 L)) (linConf fun κ ν' ↦ t * (R * A * Rᵀ) κ ν') / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((R * secondOrderSignChanged A * Rᵀ) μ ν)) := by
  rw [← secondOrderSignChanged_conj R A hR hR']
  exact tendsto_plaqStressTensorFieldCov_matrix hL (R * A * Rᵀ) μ ν

/-! ## 6. The field as defined does not keep the law of a tensor -/

/-- The turn in the plane `(1, 2)` with the cosine `3/5` and the sine `4/5`. -/
def turn34 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 3 / 5, -(4 / 5), 0;
     0, 4 / 5, 3 / 5, 0;
     0, 0, 0, 1]

/-- The potential with the one entry `(1, 3)`. -/
def pot13 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 0, 0]

lemma turn34_transpose_mul : turn34ᵀ * turn34 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn34, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]

lemma turn34_mul_transpose : turn34 * turn34ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn34, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]

/-- The tensor of the field of `pot13`. -/
lemma stressMat_pot13 :
    stressMat (pot13 - pot13ᵀ) =
      !![-(1 / 2), 0, 0, 0;
         0, 1 / 2, 0, 0;
         0, 0, -(1 / 2), 0;
         0, 0, 0, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [stressMat, pot13, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
      Matrix.trace, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]

lemma secondOrderAsDefined_pot13 :
    secondOrderAsDefined pot13 =
      !![1 / 4, 0, 0, 0;
         0, -(1 / 4), 0, 0;
         0, 0, 1 / 4, 0;
         0, 0, 0, -(1 / 4)] := by
  ext i j
  unfold secondOrderAsDefined
  rw [Matrix.of_apply, stressMat_pot13]
  fin_cases i <;> fin_cases j <;> norm_num [stressDiagSign]

/-- The entry `(1, 2)` of the second order of the field as defined at the turned potential. -/
theorem secondOrderAsDefined_turned_apply :
    secondOrderAsDefined (turn34 * pot13 * turn34ᵀ) 1 2 = 6 / 25 := by
  unfold secondOrderAsDefined
  rw [Matrix.of_apply, fldMat_conj,
    stressMat_conj turn34 _ turn34_transpose_mul turn34_mul_transpose, stressMat_pot13]
  norm_num [stressDiagSign, turn34, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]

/-- The entry `(1, 2)` of the turned matrix of the second order of the field as defined. -/
theorem turned_secondOrderAsDefined_apply :
    (turn34 * secondOrderAsDefined pot13 * turn34ᵀ) 1 2 = -(6 / 25) := by
  rw [secondOrderAsDefined_pot13]
  norm_num [turn34, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]

/-- **THE SECOND ORDER OF THE FIELD AS DEFINED DOES NOT TURN AS A TENSOR**: at the turn `turn34`
and the potential `pot13` the two matrices differ at the entry `(1, 2)`. -/
theorem secondOrderAsDefined_turn_ne :
    secondOrderAsDefined (turn34 * pot13 * turn34ᵀ) ≠
      turn34 * secondOrderAsDefined pot13 * turn34ᵀ := by
  intro h
  have h1 : (turn34 * secondOrderAsDefined pot13 * turn34ᵀ) 1 2 = 6 / 25 := by
    rw [← h]
    exact secondOrderAsDefined_turned_apply
  have h2 := turned_secondOrderAsDefined_apply
  linarith

theorem exists_turn_secondOrderAsDefined_ne :
    ∃ R A : Matrix (Fin 4) (Fin 4) ℝ, Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
      secondOrderAsDefined (R * A * Rᵀ) ≠ R * secondOrderAsDefined A * Rᵀ :=
  ⟨turn34, pot13, turn34_transpose_mul, turn34_mul_transpose, secondOrderAsDefined_turn_ne⟩

/-! ## 7. A control: a member that reads as a witness of root 383 -/

/-- The potential of the control: `π / 2` at the entries `(0, 2)` and `(1, 2)`. -/
def shearPot : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, Real.pi / 2, 0;
     0, 0, Real.pi / 2, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- At `shearPot` the component `(0, 1)` is `1/2`, the value of the witness
`plaqStressTensorField_su2ShearWitnessConfig` of root 383. -/
theorem plaqStressTensorField_linConf_shearPot {L : ℕ} (hL : 2 ≤ L) :
    plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 1 (0 : Site4D (cube4 L))
      (linConf fun κ ν' ↦ shearPot κ ν') = 1 / 2 := by
  rw [plaqStressTensorField_linConf_of_ne (μ := 0) (ν := 1) hL _ (by decide)]
  norm_num [fld, shearPot, Fin.sum_univ_four]

end

end Aperanton.StressFieldOnConstantFieldsOfOneColour4D
