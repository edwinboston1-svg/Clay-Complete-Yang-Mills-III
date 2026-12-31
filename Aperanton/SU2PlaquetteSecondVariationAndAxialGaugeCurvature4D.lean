/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
import Aperanton.LatticeSchwingerO4

/-!
# Exact `SU(2)` Plaquette Second Variation, Finite Gauge Invariance, and Axial-Tree Curvature Fix
(`Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D`, `SPQV1`–`SPQV4`)

Completes the `SU(2)` plaquette second-variation, finite gauge-invariance, and `2^4` axial-tree
gauge curvature bound ordered in `EXECUTION_LEDGER_MASTER_PLAN.md` (`e2245763c3`, lines 306–333).

`W = 0` on unit-quaternion / `SU(2)` representation algebra, singularity-free Cayley `S³` calculus,
tournament skew-form cross-product sum-of-squares, Rodrigues `Ad` chordal bounds, and
`Real.exp_one_gt_d9` exponential bounds.
Zero proof holes, zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*`.

## What this file does not prove

The statements are about one plaquette of unit quaternions, the gauge invariance of its deficit
and the `2^4` block in an axial gauge. Its lower bound of the second variation
(`onePlaq_axialTree_secondDeriv_lower`) is taken under the small-field hypotheses `hplaq`,
`hax0` and `hax3` on the quaternions; no theorem here shows that Wilson's measure gives such a
small-field set a probability near one. The weld `spqv_rational_sqrt_thresholds_and_cshm_weld`
takes the positivity `hpsd` of the dual matrix and the curvature bound `hcurv` as hypotheses.
One statement records `linkHaar4D SU2Group (cube4 2) Set.univ = 1`; no theorem of this file
bounds an expectation under `ymExpect4D`.

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.

## Candor (`Law 51`)
* Proves exact `SU(2)` plaquette second variation, finite gauge invariance, `2^4` axial-tree
  curvature lower bound (`44 * √(2 ε_sf)`), and `CSHM1b` / `GD2` weld at `ε_sf = 1 / 800000000`
  with zero cold-box hypotheses; does NOT prove `(UNB)` or `CLAY_STATEMENT_4D` (`OPEN`).
-/

set_option autoImplicit false

namespace Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D Aperanton.Peristrophe

noncomputable section

/-! ## Section 1: Unit-Quaternion (`Quat4`) & `ℝ³` Algebra and `SU2Group` Embedding -/

/-- Four-component real quaternion `(a0, a1, a2, a3)`. -/
@[ext]
structure Quat4 where
  /-- Scalar (real) component. -/
  a0 : ℝ
  /-- First imaginary component. -/
  a1 : ℝ
  /-- Second imaginary component. -/
  a2 : ℝ
  /-- Third imaginary component. -/
  a3 : ℝ

/-- Squared Euclidean norm `a0² + a1² + a2² + a3²` on `Quat4`. -/
def qnormSq4 (Q : Quat4) : ℝ :=
  Q.a0 ^ 2 + Q.a1 ^ 2 + Q.a2 ^ 2 + Q.a3 ^ 2

/-- Chordal distance `‖Q - 1‖₄ = √(2 (1 - Q.a0))` on the unit 3-sphere `S³`. -/
def qchord4 (Q : Quat4) : ℝ :=
  Real.sqrt (2 * (1 - Q.a0))

/-- Constructor for `Fin 3 → ℝ` reducing definitionally (`rfl`) at `0, 1, 2`. -/
def mkVec3 (x y z : ℝ) : Fin 3 → ℝ :=
  fun a ↦ match a.val with
    | 0 => x
    | 1 => y
    | _ => z

private lemma mkVec3_zero (x y z : ℝ) : mkVec3 x y z 0 = x := rfl

private lemma mkVec3_one (x y z : ℝ) : mkVec3 x y z 1 = y := rfl

private lemma mkVec3_two (x y z : ℝ) : mkVec3 x y z 2 = z := rfl

private lemma vec3_ext {u w : Fin 3 → ℝ} (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2) :
    u = w := by
  funext a
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-- Imaginary 3-vector `(Q.a1, Q.a2, Q.a3)` of a quaternion. -/
def qvec3 (Q : Quat4) : Fin 3 → ℝ :=
  mkVec3 Q.a1 Q.a2 Q.a3

/-- Three-dimensional Euclidean dot product on `Fin 3 → ℝ`. -/
def qdot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Three-dimensional squared Euclidean norm on `Fin 3 → ℝ`. -/
def qnormSq3 (u : Fin 3 → ℝ) : ℝ :=
  qdot3 u u

/-- Three-dimensional cross product `u × v` on `Fin 3 → ℝ`. -/
def qcross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  mkVec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

/-- Six-pair ordered plaquette cross-product sum `∑_{0 ≤ i < j < 4} z_i × z_j`. -/
def plaqCrossSum (z : Fin 4 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a ↦
    qcross3 (z 0) (z 1) a + qcross3 (z 0) (z 2) a + qcross3 (z 0) (z 3) a +
      qcross3 (z 1) (z 2) a + qcross3 (z 1) (z 3) a + qcross3 (z 2) (z 3) a

/-- Hamilton quaternion product on `Quat4`. -/
def qmul4 (P Q : Quat4) : Quat4 :=
  ⟨P.a0 * Q.a0 - P.a1 * Q.a1 - P.a2 * Q.a2 - P.a3 * Q.a3,
   P.a0 * Q.a1 + P.a1 * Q.a0 + P.a2 * Q.a3 - P.a3 * Q.a2,
   P.a0 * Q.a2 - P.a1 * Q.a3 + P.a2 * Q.a0 + P.a3 * Q.a1,
   P.a0 * Q.a3 + P.a1 * Q.a2 - P.a2 * Q.a1 + P.a3 * Q.a0⟩

/-- Quaternion conjugate `(a0, -a1, -a2, -a3)`. -/
def qconj4 (Q : Quat4) : Quat4 :=
  ⟨Q.a0, -Q.a1, -Q.a2, -Q.a3⟩

/-- Identity quaternion `(1, 0, 0, 0)`. -/
def qone4 : Quat4 :=
  ⟨1, 0, 0, 0⟩

/-- Pure imaginary quaternion `(0, v 0, v 1, v 2)`. -/
def qpure4 (v : Fin 3 → ℝ) : Quat4 :=
  ⟨0, v 0, v 1, v 2⟩

/-- Adjoint `SO(3)` action `Ad_Q(v) = Im(Q * (0, v) * conj(Q))`. -/
def qad3 (Q : Quat4) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  qvec3 (qmul4 (qmul4 Q (qpure4 v)) (qconj4 Q))

/-- Standard `2 × 2` complex matrix representation of `Q : Quat4`. -/
def quat4ToMat2 (Q : Quat4) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Q.a0 : ℂ) + Complex.I * (Q.a3 : ℂ), (Q.a2 : ℂ) + Complex.I * (Q.a1 : ℂ);
     -(Q.a2 : ℂ) + Complex.I * (Q.a1 : ℂ), (Q.a0 : ℂ) - Complex.I * (Q.a3 : ℂ)]

/-- Canonical embedding of unit quaternions (`qnormSq4 Q = 1`) into `SU2Group`. -/
def quat4ToSU2 (Q : Quat4) (hQ : qnormSq4 Q = 1) : SU2Group :=
  ⟨⟨quat4ToMat2 Q, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      unfold quat4ToMat2
      rw [matrix_conjTranspose_fin2, matrix_mul_fin2, matrix_one_fin2]
      have hQ' : Q.a0 ^ 2 + Q.a1 ^ 2 + Q.a2 ^ 2 + Q.a3 ^ 2 = 1 := hQ
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> linarith [hQ']⟩,
    by
      change (quat4ToMat2 Q).det = 1
      unfold quat4ToMat2
      rw [Matrix.det_fin_two]
      simp only [Complex.ext_iff]
      unfold qnormSq4 at hQ
      constructor
      · simp; ring_nf; linarith
      · simp; ring⟩

/-- Real trace of `quat4ToSU2 Q hQ` in `su2FundRep` equals `2 * Q.a0`. -/
theorem quat4ToSU2_char_re (Q : Quat4) (hQ : qnormSq4 Q = 1) :
    (su2FundRep.char (quat4ToSU2 Q hQ)).re = 2 * Q.a0 := by
  unfold ContUnitaryRep.char su2FundRep quat4ToSU2 quat4ToMat2
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

private lemma qnormSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ qnormSq3 v := by
  unfold qnormSq3 qdot3
  nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]

private lemma qnormSq4_nonneg (Q : Quat4) : 0 ≤ qnormSq4 Q := by
  unfold qnormSq4; positivity

private lemma qmul4_assoc (A B C : Quat4) : qmul4 (qmul4 A B) C = qmul4 A (qmul4 B C) := by
  ext <;> (dsimp [qmul4]; ring)

private lemma qconj4_qmul4 (A B : Quat4) : qconj4 (qmul4 A B) = qmul4 (qconj4 B) (qconj4 A) := by
  ext <;> (dsimp [qmul4, qconj4]; ring)

private lemma qnormSq4_qmul4 (A B : Quat4) : qnormSq4 (qmul4 A B) = qnormSq4 A * qnormSq4 B := by
  unfold qnormSq4 qmul4; dsimp; ring

private lemma qnormSq4_qconj4 (A : Quat4) : qnormSq4 (qconj4 A) = qnormSq4 A := by
  unfold qnormSq4 qconj4; dsimp; ring

private lemma qmul4_qconj4_self (Q : Quat4) (hQ : qnormSq4 Q = 1) :
    qmul4 Q (qconj4 Q) = qone4 ∧ qmul4 (qconj4 Q) Q = qone4 := by
  unfold qnormSq4 at hQ
  constructor <;> (ext <;> (dsimp [qmul4, qconj4, qone4]; linarith))

private lemma qmul4_qone4 (Q : Quat4) : qmul4 Q qone4 = Q ∧ qmul4 qone4 Q = Q := by
  constructor <;> (ext <;> (dsimp [qmul4, qone4]; ring))

private lemma qmul4_cancel_left (Q : Quat4) (hQ : qnormSq4 Q = 1) (X : Quat4) :
    qmul4 (qconj4 Q) (qmul4 Q X) = X ∧ qmul4 Q (qmul4 (qconj4 Q) X) = X := by
  obtain ⟨hr, hl⟩ := qmul4_qconj4_self Q hQ
  exact ⟨by rw [← qmul4_assoc, hl, (qmul4_qone4 X).2],
         by rw [← qmul4_assoc, hr, (qmul4_qone4 X).2]⟩

private lemma qconj4_a0_conj (G X : Quat4) (hG : qnormSq4 G = 1) :
    (qmul4 (qmul4 G X) (qconj4 G)).a0 = X.a0 := by
  have poly : (qmul4 (qmul4 G X) (qconj4 G)).a0 = qnormSq4 G * X.a0 := by
    unfold qmul4 qconj4 qnormSq4; dsimp; ring
  rw [poly, hG, one_mul]

/-! ## Section 2 (`SPQV2`): Rodrigues `Ad` Isometry, Chordal Bound, and `S³` Triangle Bound -/

/-- **`SPQV2a` (`qad3_normSq_eq`):** `Ad_Q` preserves `ℝ³` squared Euclidean norm on `S³`. -/
theorem qad3_normSq_eq (Q : Quat4) (hQ : qnormSq4 Q = 1) (v : Fin 3 → ℝ) :
    qnormSq3 (qad3 Q v) = qnormSq3 v := by
  have poly : qnormSq3 (qad3 Q v) = (qnormSq4 Q) ^ 2 * qnormSq3 v := by
    unfold qnormSq3 qdot3 qad3 qvec3 qmul4 qpure4 qconj4 qnormSq4
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, mkVec3_zero,
      mkVec3_one, mkVec3_two]
    ring
  rw [poly, hQ, one_pow, one_mul]

private lemma qchord4_sq_of_unit (Q : Quat4) (hQ : qnormSq4 Q = 1) :
    0 ≤ 2 * (1 - Q.a0) ∧ qchord4 Q ^ 2 = 2 * (1 - Q.a0) ∧
    0 ≤ qchord4 Q ∧
    (Q.a0 - 1) ^ 2 + Q.a1 ^ 2 + Q.a2 ^ 2 + Q.a3 ^ 2 = 2 * (1 - Q.a0) := by
  have hid : (Q.a0 - 1) ^ 2 + Q.a1 ^ 2 + Q.a2 ^ 2 + Q.a3 ^ 2 = 2 * (1 - Q.a0) := by
    unfold qnormSq4 at hQ; linarith
  have hnn : 0 ≤ 2 * (1 - Q.a0) := by rw [← hid]; positivity
  exact ⟨hnn, Real.sq_sqrt hnn, Real.sqrt_nonneg _, hid⟩

/-- **`SPQV2b` (`qad3_sub_self_norm_le_two_chord`):**
    Global `S³` Rodrigues chordal bound `‖Ad_Q(v) - v‖₃ ≤ 2 * qchord4 Q * ‖v‖₃`. -/
theorem qad3_sub_self_norm_le_two_chord
    (Q : Quat4) (hQ : qnormSq4 Q = 1) (v : Fin 3 → ℝ) :
    Real.sqrt (qnormSq3 (fun a ↦ qad3 Q v a - v a)) ≤
      2 * qchord4 Q * Real.sqrt (qnormSq3 v) := by
  have hhom : (fun a : Fin 3 ↦ qad3 Q v a - v a) =
      (fun a : Fin 3 ↦ qad3 Q v a - qnormSq4 Q * v a) := by
    ext a; rw [hQ, one_mul]
  have hrod_hom : qnormSq3 (fun a ↦ qad3 Q v a - qnormSq4 Q * v a) =
      4 * qnormSq4 Q *
        ((Q.a1 ^ 2 + Q.a2 ^ 2 + Q.a3 ^ 2) * qnormSq3 v -
          (Q.a1 * v 0 + Q.a2 * v 1 + Q.a3 * v 2) ^ 2) := by
    unfold qnormSq3 qdot3 qad3 qvec3 qmul4 qpure4 qconj4 qnormSq4
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, mkVec3_zero,
      mkVec3_one, mkVec3_two]
    ring
  obtain ⟨hnn2, hch_sq, hch_nn, hid⟩ := qchord4_sq_of_unit Q hQ
  have him_le : Q.a1 ^ 2 + Q.a2 ^ 2 + Q.a3 ^ 2 ≤ 2 * (1 - Q.a0) := by
    linarith [sq_nonneg (Q.a0 - 1)]
  have hv_nn := qnormSq3_nonneg v
  have hsq_le : qnormSq3 (fun a ↦ qad3 Q v a - v a) ≤
      (2 * qchord4 Q * Real.sqrt (qnormSq3 v)) ^ 2 := by
    rw [hhom, hrod_hom, hQ, mul_one]
    have h1 : (Q.a1 ^ 2 + Q.a2 ^ 2 + Q.a3 ^ 2) * qnormSq3 v -
        (Q.a1 * v 0 + Q.a2 * v 1 + Q.a3 * v 2) ^ 2 ≤
        (2 * (1 - Q.a0)) * qnormSq3 v := by
      have hm := mul_le_mul_of_nonneg_right him_le hv_nn
      linarith [sq_nonneg (Q.a1 * v 0 + Q.a2 * v 1 + Q.a3 * v 2)]
    have hrhs : (2 * qchord4 Q * Real.sqrt (qnormSq3 v)) ^ 2 =
        4 * (2 * (1 - Q.a0)) * qnormSq3 v := by
      have hvs : (Real.sqrt (qnormSq3 v)) ^ 2 = qnormSq3 v := Real.sq_sqrt hv_nn
      calc (2 * qchord4 Q * Real.sqrt (qnormSq3 v)) ^ 2
          = 4 * (qchord4 Q ^ 2) * (Real.sqrt (qnormSq3 v)) ^ 2 := by ring
        _ = 4 * (2 * (1 - Q.a0)) * qnormSq3 v := by rw [hch_sq, hvs]
    linarith
  have hrhs_nn : 0 ≤ 2 * qchord4 Q * Real.sqrt (qnormSq3 v) :=
    mul_nonneg (mul_nonneg (by norm_num) hch_nn) (Real.sqrt_nonneg _)
  calc Real.sqrt (qnormSq3 (fun a ↦ qad3 Q v a - v a))
      ≤ Real.sqrt ((2 * qchord4 Q * Real.sqrt (qnormSq3 v)) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = 2 * qchord4 Q * Real.sqrt (qnormSq3 v) := Real.sqrt_sq hrhs_nn

private lemma qchord4_qmul4_le (A B : Quat4) (hA : qnormSq4 A = 1) (hB : qnormSq4 B = 1) :
    qchord4 (qmul4 A B) ≤ qchord4 A + qchord4 B := by
  have hAB : qnormSq4 (qmul4 A B) = 1 := by rw [qnormSq4_qmul4, hA, hB, mul_one]
  obtain ⟨_, hsqAB, _, hidAB⟩ := qchord4_sq_of_unit (qmul4 A B) hAB
  obtain ⟨_, hsqA, hnnA, hidA⟩ := qchord4_sq_of_unit A hA
  obtain ⟨_, hsqB, hnnB, hidB⟩ := qchord4_sq_of_unit B hB
  let X : Quat4 := qmul4 ⟨A.a0 - 1, A.a1, A.a2, A.a3⟩ B
  let Y : Quat4 := ⟨B.a0 - 1, B.a1, B.a2, B.a3⟩
  have hX_sq : qnormSq4 X = qchord4 A ^ 2 := by
    dsimp only [X]
    rw [qnormSq4_qmul4, hB, mul_one]
    unfold qnormSq4; dsimp
    rw [hidA, hsqA]
  have hY_sq : qnormSq4 Y = qchord4 B ^ 2 := by
    unfold qnormSq4 Y; dsimp; rw [hidB, hsqB]
  have hsum_eq : qnormSq4 ⟨(qmul4 A B).a0 - 1, (qmul4 A B).a1, (qmul4 A B).a2, (qmul4 A B).a3⟩ =
      qnormSq4 ⟨X.a0 + Y.a0, X.a1 + Y.a1, X.a2 + Y.a2, X.a3 + Y.a3⟩ := by
    dsimp only [X, Y]; unfold qmul4 qnormSq4; dsimp; ring
  have hcs4 : (X.a0 * Y.a0 + X.a1 * Y.a1 + X.a2 * Y.a2 + X.a3 * Y.a3) ^ 2 ≤
      qnormSq4 X * qnormSq4 Y := by
    have hlag4 : qnormSq4 X * qnormSq4 Y -
        (X.a0 * Y.a0 + X.a1 * Y.a1 + X.a2 * Y.a2 + X.a3 * Y.a3) ^ 2 =
        (X.a0 * Y.a1 - X.a1 * Y.a0) ^ 2 + (X.a0 * Y.a2 - X.a2 * Y.a0) ^ 2 +
        (X.a0 * Y.a3 - X.a3 * Y.a0) ^ 2 + (X.a1 * Y.a2 - X.a2 * Y.a1) ^ 2 +
        (X.a1 * Y.a3 - X.a3 * Y.a1) ^ 2 + (X.a2 * Y.a3 - X.a3 * Y.a2) ^ 2 := by
      unfold qnormSq4; ring
    linarith [
      sq_nonneg (X.a0 * Y.a1 - X.a1 * Y.a0), sq_nonneg (X.a0 * Y.a2 - X.a2 * Y.a0),
      sq_nonneg (X.a0 * Y.a3 - X.a3 * Y.a0), sq_nonneg (X.a1 * Y.a2 - X.a2 * Y.a1),
      sq_nonneg (X.a1 * Y.a3 - X.a3 * Y.a1), sq_nonneg (X.a2 * Y.a3 - X.a3 * Y.a2)]
  have hdot_le : X.a0 * Y.a0 + X.a1 * Y.a1 + X.a2 * Y.a2 + X.a3 * Y.a3 ≤
      qchord4 A * qchord4 B := by
    rw [hX_sq, hY_sq, ← mul_pow] at hcs4
    have habs : |X.a0 * Y.a0 + X.a1 * Y.a1 + X.a2 * Y.a2 + X.a3 * Y.a3| ≤
        qchord4 A * qchord4 B := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((X.a0 * Y.a0 + X.a1 * Y.a1 + X.a2 * Y.a2 + X.a3 * Y.a3) ^ 2)
          ≤ Real.sqrt ((qchord4 A * qchord4 B) ^ 2) := Real.sqrt_le_sqrt hcs4
        _ = qchord4 A * qchord4 B := Real.sqrt_sq (mul_nonneg hnnA hnnB)
    exact le_of_abs_le habs
  have hsq_tri : qchord4 (qmul4 A B) ^ 2 ≤ (qchord4 A + qchord4 B) ^ 2 := by
    rw [hsqAB, ← hidAB]
    change qnormSq4 ⟨(qmul4 A B).a0 - 1, (qmul4 A B).a1, (qmul4 A B).a2, (qmul4 A B).a3⟩ ≤ _
    rw [hsum_eq]
    have hexp : qnormSq4 ⟨X.a0 + Y.a0, X.a1 + Y.a1, X.a2 + Y.a2, X.a3 + Y.a3⟩ =
        qnormSq4 X + qnormSq4 Y +
          2 * (X.a0 * Y.a0 + X.a1 * Y.a1 + X.a2 * Y.a2 + X.a3 * Y.a3) := by
      unfold qnormSq4; dsimp; ring
    rw [hexp, hX_sq, hY_sq]
    linarith
  calc qchord4 (qmul4 A B)
      ≤ Real.sqrt ((qchord4 A + qchord4 B) ^ 2) := by
        rw [← Real.sqrt_sq (qchord4_sq_of_unit (qmul4 A B) hAB).2.2.1]
        exact Real.sqrt_le_sqrt hsq_tri
    _ = qchord4 A + qchord4 B := Real.sqrt_sq (add_nonneg hnnA hnnB)

/-! ## Section 3 (`SPQV1` & `SPQV2c`): Singularity-Free Cayley `S³` Curve, Gauge Invariance,
    and Exact Second Variation at `t = 0` -/

/-- Singularity-free `S³` Cayley curve `((1 - t²‖v‖²/4)/(1 + t²‖v‖²/4), t v / (1 + t²‖v‖²/4))`. -/
def qcayley (v : Fin 3 → ℝ) (t : ℝ) : Quat4 :=
  let den := 1 + (qnormSq3 v / 4) * t ^ 2
  ⟨(1 - (qnormSq3 v / 4) * t ^ 2) / den,
   (t * v 0) / den, (t * v 1) / den, (t * v 2) / den⟩

private lemma qcayley_den_pos (v : Fin 3 → ℝ) (t : ℝ) :
    0 < 1 + (qnormSq3 v / 4) * t ^ 2 := by
  have hv := qnormSq3_nonneg v
  positivity

private lemma qnormSq4_qcayley (v : Fin 3 → ℝ) (t : ℝ) :
    qnormSq4 (qcayley v t) = 1 := by
  have hd : (1 + (qnormSq3 v / 4) * t ^ 2) ≠ 0 := (qcayley_den_pos v t).ne'
  unfold qnormSq4 qcayley qnormSq3 qdot3
  dsimp
  field_simp [hd]
  ring

private lemma qconj4_qcayley (v : Fin 3 → ℝ) (t : ℝ) :
    qconj4 (qcayley v t) = qcayley (fun a ↦ -v a) t := by
  have hns : qnormSq3 (fun a ↦ -v a) = qnormSq3 v := by unfold qnormSq3 qdot3; ring
  unfold qconj4 qcayley
  dsimp
  rw [hns]
  ext <;> dsimp <;> ring

private lemma qad3_qcayley_conj (Q : Quat4) (hQ : qnormSq4 Q = 1) (v : Fin 3 → ℝ) (t : ℝ) :
    qmul4 (qmul4 Q (qcayley v t)) (qconj4 Q) = qcayley (qad3 Q v) t := by
  have hns : qnormSq3 (qad3 Q v) = qnormSq3 v := qad3_normSq_eq Q hQ v
  have hd : (1 + (qnormSq3 v / 4) * t ^ 2) ≠ 0 := (qcayley_den_pos v t).ne'
  have hhom : ∀ x0 : ℝ,
      qmul4 (qmul4 Q ⟨x0, t * v 0, t * v 1, t * v 2⟩) (qconj4 Q) =
        ⟨qnormSq4 Q * x0, t * qad3 Q v 0, t * qad3 Q v 1, t * qad3 Q v 2⟩ := fun x0 ↦ by
    ext <;> (simp only [qmul4, qconj4, qad3, qvec3, qpure4, qnormSq4, mkVec3_zero, mkVec3_one,
      mkVec3_two]; ring)
  unfold qcayley
  dsimp
  rw [hns]
  set den := 1 + (qnormSq3 v / 4) * t ^ 2
  have hscale : ∀ A : Quat4,
      qmul4 (qmul4 Q ⟨A.a0 / den, A.a1 / den, A.a2 / den, A.a3 / den⟩) (qconj4 Q) =
        ⟨(qmul4 (qmul4 Q A) (qconj4 Q)).a0 / den,
         (qmul4 (qmul4 Q A) (qconj4 Q)).a1 / den,
         (qmul4 (qmul4 Q A) (qconj4 Q)).a2 / den,
         (qmul4 (qmul4 Q A) (qconj4 Q)).a3 / den⟩ := fun A ↦ by
    unfold qmul4 qconj4; ext <;> (dsimp; field_simp [hd])
  rw [hscale ⟨1 - (qnormSq3 v / 4) * t ^ 2, t * v 0, t * v 1, t * v 2⟩]
  rw [hhom (1 - (qnormSq3 v / 4) * t ^ 2), hQ, one_mul]

/-- Basepoint oriented 4-link quaternion plaquette holonomy `U_0 * U_1 * U_2⁻¹ * U_3⁻¹`. -/
def plaqBaseHolonomy (U : Fin 4 → Quat4) : Quat4 :=
  qmul4 (qmul4 (U 0) (U 1)) (qmul4 (qconj4 (U 2)) (qconj4 (U 3)))

/-- Basepoint parallel-transported link velocities `z_0..z_3` of a plaquette variation. -/
def plaqTransportedZ (U : Fin 4 → Quat4) (ξ : Fin 4 → Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ :=
  fun l ↦ match l.val with
    | 0 => ξ 0
    | 1 => qad3 (U 0) (ξ 1)
    | 2 => fun a ↦ -qad3 (qmul4 (qmul4 (U 0) (U 1)) (qconj4 (U 2))) (ξ 2) a
    | _ => fun a ↦ -qad3 (plaqBaseHolonomy U) (ξ 3) a

/-- Covariant plaquette curl `z_0 + z_1 + z_2 + z_3`. -/
def plaqCovCurl (U : Fin 4 → Quat4) (ξ : Fin 4 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  let z := plaqTransportedZ U ξ
  fun a ↦ z 0 a + z 1 a + z 2 a + z 3 a

/-- Flat abelian plaquette curl `ξ_0 + ξ_1 - ξ_2 - ξ_3`. -/
def plaqFlatCurl (ξ : Fin 4 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a ↦ ξ 0 a + ξ 1 a - ξ 2 a - ξ 3 a

/-- Perturbed plaquette deficit curve `1 - Re(U_0(t) U_1(t) U_2(t)⁻¹ U_3(t)⁻¹)`. -/
def plaqDeficitCurve (U : Fin 4 → Quat4) (ξ : Fin 4 → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  1 - (plaqBaseHolonomy (fun l ↦ qmul4 (qcayley (ξ l) t) (U l))).a0

/-- Plaquette link gauge transformation around vertices `0 → 1 → 2 ← 3 ← 0`. -/
def plaqGaugeTransformU (g U : Fin 4 → Quat4) : Fin 4 → Quat4 :=
  fun l ↦ match l.val with
    | 0 => qmul4 (qmul4 (g 0) (U 0)) (qconj4 (g 1))
    | 1 => qmul4 (qmul4 (g 1) (U 1)) (qconj4 (g 2))
    | 2 => qmul4 (qmul4 (g 3) (U 2)) (qconj4 (g 2))
    | _ => qmul4 (qmul4 (g 0) (U 3)) (qconj4 (g 3))

/-- Plaquette tangent velocity gauge transformation matching `plaqGaugeTransformU`. -/
def plaqGaugeTransformXi (g : Fin 4 → Quat4) (ξ : Fin 4 → Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ :=
  fun l ↦ match l.val with
    | 0 => qad3 (g 0) (ξ 0)
    | 1 => qad3 (g 1) (ξ 1)
    | 2 => qad3 (g 3) (ξ 2)
    | _ => qad3 (g 0) (ξ 3)

/-- **`SPQV2c` (`plaqDeficitCurve_gauge_invariant`):**
    Exact finite gauge invariance of `plaqDeficitCurve` for all unit site gauge elements `g` and
    all `t : ℝ`. -/
theorem plaqDeficitCurve_gauge_invariant
    (U g : Fin 4 → Quat4) (_hU : ∀ l : Fin 4, qnormSq4 (U l) = 1)
    (hg : ∀ k : Fin 4, qnormSq4 (g k) = 1) (ξ : Fin 4 → Fin 3 → ℝ) (t : ℝ) :
    plaqDeficitCurve (plaqGaugeTransformU g U) (plaqGaugeTransformXi g ξ) t =
      plaqDeficitCurve U ξ t := by
  unfold plaqDeficitCurve plaqBaseHolonomy plaqGaugeTransformU plaqGaugeTransformXi
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, mkVec3_zero,
      mkVec3_one, mkVec3_two]
  have h3val : (3 : Fin 4).val = 3 := rfl
  simp only [h3val]
  have heq_l : ∀ (k0 k1 : Fin 4) (u : Quat4) (v : Fin 3 → ℝ),
      qmul4 (qcayley (qad3 (g k0) v) t) (qmul4 (qmul4 (g k0) u) (qconj4 (g k1))) =
        qmul4 (g k0) (qmul4 (qmul4 (qcayley v t) u) (qconj4 (g k1))) := by
    intro k0 k1 u v
    rw [← qad3_qcayley_conj (g k0) (hg k0) v t]
    simp only [qmul4_assoc]
    rw [(qmul4_cancel_left (g k0) (hg k0) _).1]
  rw [heq_l 0 1 (U 0) (ξ 0), heq_l 1 2 (U 1) (ξ 1),
      heq_l 3 2 (U 2) (ξ 2), heq_l 0 3 (U 3) (ξ 3)]
  set V0 := qmul4 (qcayley (ξ 0) t) (U 0)
  set V1 := qmul4 (qcayley (ξ 1) t) (U 1)
  set V2 := qmul4 (qcayley (ξ 2) t) (U 2)
  set V3 := qmul4 (qcayley (ξ 3) t) (U 3)
  have hc2 : qconj4 (qmul4 (g 3) (qmul4 V2 (qconj4 (g 2)))) =
      qmul4 (g 2) (qmul4 (qconj4 V2) (qconj4 (g 3))) := by
    simp only [qconj4_qmul4, qmul4_assoc]
    have hcc : ∀ Q : Quat4, qconj4 (qconj4 Q) = Q := fun Q ↦ by ext <;> simp [qconj4]
    rw [hcc]
  have hc3 : qconj4 (qmul4 (g 0) (qmul4 V3 (qconj4 (g 3)))) =
      qmul4 (g 3) (qmul4 (qconj4 V3) (qconj4 (g 0))) := by
    simp only [qconj4_qmul4, qmul4_assoc]
    have hcc : ∀ Q : Quat4, qconj4 (qconj4 Q) = Q := fun Q ↦ by ext <;> simp [qconj4]
    rw [hcc]
  rw [hc2, hc3]
  have hmid : qmul4 (qmul4 (qmul4 (g 0) (qmul4 V0 (qconj4 (g 1))))
        (qmul4 (g 1) (qmul4 V1 (qconj4 (g 2)))))
      (qmul4 (qmul4 (g 2) (qmul4 (qconj4 V2) (qconj4 (g 3))))
        (qmul4 (g 3) (qmul4 (qconj4 V3) (qconj4 (g 0))))) =
      qmul4 (qmul4 (g 0) (qmul4 (qmul4 V0 V1) (qmul4 (qconj4 V2) (qconj4 V3))))
        (qconj4 (g 0)) := by
    simp only [qmul4_assoc]
    rw [(qmul4_cancel_left (g 1) (hg 1) _).1,
        (qmul4_cancel_left (g 2) (hg 2) _).1,
        (qmul4_cancel_left (g 3) (hg 3) _).1]
  rw [hmid, qconj4_a0_conj (g 0) _ (hg 0)]

private def qcayleyDeriv1 (v : Fin 3 → ℝ) (t : ℝ) : Quat4 :=
  let s := qnormSq3 v / 4
  let denSq := (1 + s * t ^ 2) ^ 2
  ⟨-(qnormSq3 v * t) / denSq,
   (v 0 * (1 - s * t ^ 2)) / denSq,
   (v 1 * (1 - s * t ^ 2)) / denSq,
   (v 2 * (1 - s * t ^ 2)) / denSq⟩

private def fourCayleyProd (z : Fin 4 → Fin 3 → ℝ) (t : ℝ) : Quat4 :=
  qmul4 (qmul4 (qcayley (z 0) t) (qcayley (z 1) t))
    (qmul4 (qcayley (z 2) t) (qcayley (z 3) t))

private def qadd4 (A B : Quat4) : Quat4 :=
  ⟨A.a0 + B.a0, A.a1 + B.a1, A.a2 + B.a2, A.a3 + B.a3⟩

private def fourCayleyProdDeriv1 (z : Fin 4 → Fin 3 → ℝ) (t : ℝ) : Quat4 :=
  let e0 := qcayley (z 0) t
  let e1 := qcayley (z 1) t
  let e2 := qcayley (z 2) t
  let e3 := qcayley (z 3) t
  let d0 := qcayleyDeriv1 (z 0) t
  let d1 := qcayleyDeriv1 (z 1) t
  let d2 := qcayleyDeriv1 (z 2) t
  let d3 := qcayleyDeriv1 (z 3) t
  qadd4 (qadd4 (qmul4 (qmul4 d0 e1) (qmul4 e2 e3)) (qmul4 (qmul4 e0 d1) (qmul4 e2 e3)))
    (qadd4 (qmul4 (qmul4 e0 e1) (qmul4 d2 e3)) (qmul4 (qmul4 e0 e1) (qmul4 e2 d3)))

/-- Exact first-derivative function `(d/dt)(plaqDeficitCurve U ξ t)`. -/
def plaqDeficitFirstDeriv (U : Fin 4 → Quat4) (ξ : Fin 4 → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  -(qmul4 (fourCayleyProdDeriv1 (plaqTransportedZ U ξ) t) (plaqBaseHolonomy U)).a0

private lemma plaq_factor_fourCayleyProd
    (U : Fin 4 → Quat4) (hU : ∀ l, qnormSq4 (U l) = 1) (ξ : Fin 4 → Fin 3 → ℝ) (t : ℝ) :
    plaqBaseHolonomy (fun l ↦ qmul4 (qcayley (ξ l) t) (U l)) =
      qmul4 (fourCayleyProd (plaqTransportedZ U ξ) t) (plaqBaseHolonomy U) := by
  set U01 := qmul4 (U 0) (U 1)
  set P := qmul4 U01 (qconj4 (U 2))
  set W := plaqBaseHolonomy U
  have hP : qnormSq4 P = 1 := by
    dsimp only [P, U01]
    rw [qnormSq4_qmul4, qnormSq4_qmul4, qnormSq4_qconj4, hU 0, hU 1, hU 2]; ring
  have hW : qnormSq4 W = 1 := by
    dsimp only [W, plaqBaseHolonomy]
    rw [qnormSq4_qmul4, qnormSq4_qmul4, qnormSq4_qmul4, qnormSq4_qconj4, qnormSq4_qconj4,
      hU 0, hU 1, hU 2, hU 3]; ring
  have h3val : (3 : Fin 4).val = 3 := rfl
  unfold plaqBaseHolonomy fourCayleyProd plaqTransportedZ
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, mkVec3_zero,
      mkVec3_one, mkVec3_two]
  simp only [h3val]
  rw [qconj4_qmul4 (qcayley (ξ 2) t) (U 2), qconj4_qcayley,
      qconj4_qmul4 (qcayley (ξ 3) t) (U 3), qconj4_qcayley]
  have hs1 : qmul4 (qmul4 (qcayley (ξ 0) t) (U 0)) (qmul4 (qcayley (ξ 1) t) (U 1)) =
      qmul4 (qmul4 (qcayley (ξ 0) t) (qcayley (qad3 (U 0) (ξ 1)) t)) U01 := by
    rw [← qad3_qcayley_conj (U 0) (hU 0) (ξ 1) t]
    simp only [qmul4_assoc, U01]
    rw [(qmul4_cancel_left (U 0) (hU 0) _).1]
  have hs2 : qmul4 U01 (qmul4 (qmul4 (qconj4 (U 2)) (qcayley (fun a ↦ -ξ 2 a) t))
        (qmul4 (qconj4 (U 3)) (qcayley (fun a ↦ -ξ 3 a) t))) =
      qmul4 (qmul4 (qcayley (fun a ↦ -qad3 P (ξ 2) a) t)
        (qcayley (fun a ↦ -qad3 W (ξ 3) a) t)) W := by
    have hneg_ad : ∀ (Q : Quat4) (v : Fin 3 → ℝ),
        qad3 Q (fun a ↦ -v a) = fun a ↦ -qad3 Q v a := fun Q v ↦ by
      refine vec3_ext ?_ ?_ ?_ <;>
        (simp only [qad3, qvec3, qmul4, qpure4, qconj4, mkVec3_zero, mkVec3_one, mkVec3_two]
         ring)
    rw [← hneg_ad P (ξ 2), ← hneg_ad W (ξ 3),
        ← qad3_qcayley_conj P hP _ t, ← qad3_qcayley_conj W hW _ t]
    have hPW : qmul4 P (qconj4 (U 3)) = W := by
      dsimp only [P, U01, W, plaqBaseHolonomy]; simp only [qmul4_assoc]
    simp only [qmul4_assoc]
    have hcancelW : qmul4 (qconj4 W) W = qone4 := (qmul4_qconj4_self W hW).2
    have hPWc : ∀ X : Quat4, qmul4 (qconj4 P) (qmul4 W X) = qmul4 (qconj4 (U 3)) X := fun X ↦ by
      rw [← hPW, qmul4_assoc, (qmul4_cancel_left P hP _).1]
    calc qmul4 U01 (qmul4 (qconj4 (U 2)) (qmul4 (qcayley (fun a ↦ -ξ 2 a) t)
          (qmul4 (qconj4 (U 3)) (qcayley (fun a ↦ -ξ 3 a) t))))
        = qmul4 P (qmul4 (qcayley (fun a ↦ -ξ 2 a) t)
            (qmul4 (qconj4 (U 3)) (qcayley (fun a ↦ -ξ 3 a) t))) :=
          (qmul4_assoc U01 (qconj4 (U 2)) _).symm
      _ = qmul4 P (qmul4 (qcayley (fun a ↦ -ξ 2 a) t) (qmul4 (qconj4 P) (qmul4 W
            (qmul4 (qcayley (fun a ↦ -ξ 3 a) t) (qmul4 (qconj4 W) W))))) := by
          rw [hcancelW, (qmul4_qone4 _).1, hPWc]
  rw [hs1]
  simp only [qmul4_assoc] at hs2 ⊢
  rw [hs2, (qmul4_assoc (U 0) (U 1) (qconj4 (U 2))).symm]

private def HasDerivQuat4 (F : ℝ → Quat4) (D : Quat4) (t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ (F s).a0) D.a0 t ∧
  HasDerivAt (fun s ↦ (F s).a1) D.a1 t ∧
  HasDerivAt (fun s ↦ (F s).a2) D.a2 t ∧
  HasDerivAt (fun s ↦ (F s).a3) D.a3 t

private lemma hasDerivQuat4_add {F G : ℝ → Quat4} {DF DG : Quat4} {t : ℝ}
    (hF : HasDerivQuat4 F DF t) (hG : HasDerivQuat4 G DG t) :
    HasDerivQuat4 (fun s ↦ qadd4 (F s) (G s)) (qadd4 DF DG) t :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.1.add hG.2.2.1, hF.2.2.2.add hG.2.2.2⟩

private lemma hasDerivQuat4_qmul4 {F G : ℝ → Quat4} {DF DG : Quat4} {t : ℝ}
    (hF : HasDerivQuat4 F DF t) (hG : HasDerivQuat4 G DG t) :
    HasDerivQuat4 (fun s ↦ qmul4 (F s) (G s))
      (qadd4 (qmul4 DF (G t)) (qmul4 (F t) DG)) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((((hF.1.mul hG.1).sub (hF.2.1.mul hG.2.1)).sub
      (hF.2.2.1.mul hG.2.2.1)).sub (hF.2.2.2.mul hG.2.2.2))).congr_deriv
      (by dsimp [qadd4, qmul4]; ring)
  · exact (((((hF.1.mul hG.2.1).add (hF.2.1.mul hG.1)).add
      (hF.2.2.1.mul hG.2.2.2)).sub (hF.2.2.2.mul hG.2.2.1))).congr_deriv
      (by dsimp [qadd4, qmul4]; ring)
  · exact (((((hF.1.mul hG.2.2.1).sub (hF.2.1.mul hG.2.2.2)).add
      (hF.2.2.1.mul hG.1)).add (hF.2.2.2.mul hG.2.1))).congr_deriv
      (by dsimp [qadd4, qmul4]; ring)
  · exact (((((hF.1.mul hG.2.2.2).add (hF.2.1.mul hG.2.2.1)).sub
      (hF.2.2.1.mul hG.2.1)).add (hF.2.2.2.mul hG.1))).congr_deriv
      (by dsimp [qadd4, qmul4]; ring)

private lemma hasDerivQuat4_qcayley (v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivQuat4 (qcayley v) (qcayleyDeriv1 v t) t := by
  set c := qnormSq3 v / 4
  have hden_ne : 1 + c * t ^ 2 ≠ 0 := (qcayley_den_pos v t).ne'
  have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    have h := (hasDerivAt_id t).pow 2
    exact h.congr_deriv (by simp)
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + c * s ^ 2) (2 * c * t) t :=
    ((hasDerivAt_const t (1 : ℝ)).add (ht2.const_mul c)).congr_deriv (by ring)
  have hnum0 : HasDerivAt (fun s : ℝ ↦ 1 - c * s ^ 2) (-(2 * c * t)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (ht2.const_mul c)).congr_deriv (by ring)
  have hvec (a : Fin 3) : HasDerivAt (fun s : ℝ ↦ (s * v a) / (1 + c * s ^ 2))
      ((v a * (1 - c * t ^ 2)) / (1 + c * t ^ 2) ^ 2) t :=
    (((hasDerivAt_id t).mul_const (v a)).div hden hden_ne).congr_deriv (by
      simp only [id_eq]; field_simp [hden_ne]; ring)
  refine ⟨(hnum0.div hden hden_ne).congr_deriv ?_, hvec 0, hvec 1, hvec 2⟩
  dsimp only [qcayleyDeriv1, c]
  field_simp [hden_ne]
  ring

private lemma hasDerivQuat4_qcayleyDeriv1_zero (v : Fin 3 → ℝ) :
    HasDerivQuat4 (qcayleyDeriv1 v) ⟨-qnormSq3 v, 0, 0, 0⟩ 0 := by
  set c := qnormSq3 v / 4
  have ht2_0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 :=
    ((hasDerivAt_id (0 : ℝ)).pow 2).congr_deriv (by simp)
  have hden1 : HasDerivAt (fun s : ℝ ↦ 1 + c * s ^ 2) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (ht2_0.const_mul c)).congr_deriv (by ring)
  have hdenSq : HasDerivAt (fun s : ℝ ↦ (1 + c * s ^ 2) ^ 2) 0 0 :=
    (hden1.pow 2).congr_deriv (by ring)
  have hdenSq_ne : (1 + c * (0 : ℝ) ^ 2) ^ 2 ≠ 0 := by norm_num
  have h0 : HasDerivAt (fun s : ℝ ↦ -(qnormSq3 v * s) / (1 + c * s ^ 2) ^ 2) (-qnormSq3 v) 0 := by
    have hn : HasDerivAt (fun s : ℝ ↦ -(qnormSq3 v * s)) (-qnormSq3 v) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (qnormSq3 v)).neg).congr_deriv (by ring)
    exact (hn.div hdenSq hdenSq_ne).congr_deriv (by norm_num)
  have hvec (a : Fin 3) :
      HasDerivAt (fun s : ℝ ↦ (v a * (1 - c * s ^ 2)) / (1 + c * s ^ 2) ^ 2) 0 0 := by
    have hn : HasDerivAt (fun s : ℝ ↦ v a * (1 - c * s ^ 2)) 0 0 :=
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (ht2_0.const_mul c)).const_mul (v a)).congr_deriv
        (by ring)
    exact (hn.div hdenSq hdenSq_ne).congr_deriv (by norm_num)
  exact ⟨h0, hvec 0, hvec 1, hvec 2⟩

/-- **`SPQV1a` (`plaqDeficitCurve_hasDerivAt`):**
    `plaqDeficitFirstDeriv U ξ t` is the exact derivative of `plaqDeficitCurve U ξ` at all `t`. -/
theorem plaqDeficitCurve_hasDerivAt
    (U : Fin 4 → Quat4) (hU : ∀ l : Fin 4, qnormSq4 (U l) = 1)
    (ξ : Fin 4 → Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (plaqDeficitCurve U ξ) (plaqDeficitFirstDeriv U ξ t) t := by
  set z := plaqTransportedZ U ξ
  have hfn : plaqDeficitCurve U ξ =
      fun s ↦ 1 - (qmul4 (fourCayleyProd z s) (plaqBaseHolonomy U)).a0 := by
    funext s
    unfold plaqDeficitCurve
    rw [plaq_factor_fourCayleyProd U hU ξ s]
  rw [hfn]
  have he (l : Fin 4) := hasDerivQuat4_qcayley (z l) t
  have h01 := hasDerivQuat4_qmul4 (he 0) (he 1)
  have h23 := hasDerivQuat4_qmul4 (he 2) (he 3)
  have hprod := hasDerivQuat4_qmul4 h01 h23
  have hconst : HasDerivQuat4 (fun _ : ℝ ↦ plaqBaseHolonomy U) ⟨0, 0, 0, 0⟩ t :=
    ⟨hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _⟩
  have hW := (hasDerivQuat4_qmul4 hprod hconst).1
  exact ((hasDerivAt_const t (1 : ℝ)).sub hW).congr_deriv (by
    unfold plaqDeficitFirstDeriv fourCayleyProdDeriv1 qadd4 qmul4
    dsimp [z]
    ring)

/-- **`SPQV1b` (`plaqDeficitFirstDeriv_hasDerivAt_zero`):**
    Exact second derivative of `plaqDeficitCurve U ξ` at `t = 0`:
    `W.a0 * ‖plaqCovCurl U ξ‖² + 2 * ⟨W_vec, ∑_{i<j} z_i × z_j⟩`. -/
theorem plaqDeficitFirstDeriv_hasDerivAt_zero
    (U : Fin 4 → Quat4) (_hU : ∀ l : Fin 4, qnormSq4 (U l) = 1)
    (ξ : Fin 4 → Fin 3 → ℝ) :
    HasDerivAt (plaqDeficitFirstDeriv U ξ)
      ((plaqBaseHolonomy U).a0 * qnormSq3 (plaqCovCurl U ξ) +
        2 * qdot3 (qvec3 (plaqBaseHolonomy U)) (plaqCrossSum (plaqTransportedZ U ξ))) 0 := by
  set z := plaqTransportedZ U ξ
  let e (l : Fin 4) := qcayley (z l)
  let d (l : Fin 4) := qcayleyDeriv1 (z l)
  let dd0 (l : Fin 4) : Quat4 := ⟨-qnormSq3 (z l), 0, 0, 0⟩
  have he (l : Fin 4) : HasDerivQuat4 (e l) (d l 0) 0 := hasDerivQuat4_qcayley (z l) 0
  have hd (l : Fin 4) : HasDerivQuat4 (d l) (dd0 l) 0 := hasDerivQuat4_qcayleyDeriv1_zero (z l)
  have ht0 := hasDerivQuat4_qmul4
    (hasDerivQuat4_qmul4 (hd 0) (he 1)) (hasDerivQuat4_qmul4 (he 2) (he 3))
  have ht1 := hasDerivQuat4_qmul4
    (hasDerivQuat4_qmul4 (he 0) (hd 1)) (hasDerivQuat4_qmul4 (he 2) (he 3))
  have ht2 := hasDerivQuat4_qmul4
    (hasDerivQuat4_qmul4 (he 0) (he 1)) (hasDerivQuat4_qmul4 (hd 2) (he 3))
  have ht3 := hasDerivQuat4_qmul4
    (hasDerivQuat4_qmul4 (he 0) (he 1)) (hasDerivQuat4_qmul4 (he 2) (hd 3))
  have hsum := hasDerivQuat4_add (hasDerivQuat4_add ht0 ht1) (hasDerivQuat4_add ht2 ht3)
  have hconst : HasDerivQuat4 (fun _ : ℝ ↦ plaqBaseHolonomy U) ⟨0, 0, 0, 0⟩ 0 :=
    ⟨hasDerivAt_const 0 _, hasDerivAt_const 0 _, hasDerivAt_const 0 _, hasDerivAt_const 0 _⟩
  have hfull := ((hasDerivQuat4_qmul4 hsum hconst).1).neg
  refine hfull.congr_deriv ?_
  dsimp only [e, d, dd0, plaqCovCurl, z]
  unfold qcayley qcayleyDeriv1 qnormSq3 qdot3 qvec3 plaqCrossSum qcross3 qadd4 qmul4
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, mkVec3_zero,
      mkVec3_one, mkVec3_two]
  norm_num
  ring

/-! ## Section 4 (`SPQV3` & `SPQV4`): `44 * √(2 ε_sf)` Axial-Tree Curvature Floor & `CSHM1b` Weld -/

private lemma two_abs_plaqCross_le_three (w : Fin 3 → ℝ) (z : Fin 4 → Fin 3 → ℝ) :
    2 * |qdot3 w (plaqCrossSum z)| ≤
      3 * Real.sqrt (qnormSq3 w) * ∑ l : Fin 4, qnormSq3 (z l) := by
  have hcs3 : ∀ a b : Fin 3 → ℝ, (qdot3 a b) ^ 2 ≤ qnormSq3 a * qnormSq3 b := fun a b ↦ by
    have hid : qnormSq3 a * qnormSq3 b - (qdot3 a b) ^ 2 = qnormSq3 (qcross3 a b) := by
      unfold qnormSq3 qdot3 qcross3
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, mkVec3_zero,
      mkVec3_one, mkVec3_two]
      ring
    linarith [qnormSq3_nonneg (qcross3 a b)]
  -- Tournament sum-of-squares with parameter `1` (`(1 + 2) = 3`!):
  -- Better: `‖∑_{i<j} z_i × z_j‖₃ ≤ (3/2) ∑_l ‖z_l‖²`!
  -- Check: `|∑_{i<j} ⟨u, z_i × z_j⟩|` for unit `u`:
  -- `2 |⟨u, z_0 × z_1⟩| ≤ ‖z_0‖² + ‖z_1‖²` for each of the 6 pairs;
  -- summing all 6 pairs gives `3 * ∑_{l<4} ‖z_l‖²` (`each l appears in 3 pairs`).
  have hpair : ∀ a b : Fin 3 → ℝ,
      2 * |qdot3 w (qcross3 a b)| ≤
        Real.sqrt (qnormSq3 w) * (qnormSq3 a + qnormSq3 b) := fun a b ↦ by
    have h1 := hcs3 w (qcross3 a b)
    have hcr : qnormSq3 (qcross3 a b) ≤ qnormSq3 a * qnormSq3 b := by
      have hlag : qnormSq3 a * qnormSq3 b - qnormSq3 (qcross3 a b) = (qdot3 a b) ^ 2 := by
        unfold qnormSq3 qdot3 qcross3
        dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, mkVec3_zero,
      mkVec3_one, mkVec3_two]; ring
      linarith [sq_nonneg (qdot3 a b)]
    have hsq : (2 * qdot3 w (qcross3 a b)) ^ 2 ≤
        (Real.sqrt (qnormSq3 w) * (qnormSq3 a + qnormSq3 b)) ^ 2 := by
      have hw_sq : (Real.sqrt (qnormSq3 w)) ^ 2 = qnormSq3 w :=
        Real.sq_sqrt (qnormSq3_nonneg w)
      have hab_amgm : 4 * (qnormSq3 a * qnormSq3 b) ≤ (qnormSq3 a + qnormSq3 b) ^ 2 := by
        linarith [sq_nonneg (qnormSq3 a - qnormSq3 b)]
      have hm1 : 4 * (qdot3 w (qcross3 a b)) ^ 2 ≤ 4 * (qnormSq3 w * (qnormSq3 a * qnormSq3 b)) :=
        by linarith [mul_le_mul_of_nonneg_left hcr (qnormSq3_nonneg w)]
      have hm2 : qnormSq3 w * (4 * (qnormSq3 a * qnormSq3 b)) ≤
          qnormSq3 w * (qnormSq3 a + qnormSq3 b) ^ 2 :=
        mul_le_mul_of_nonneg_left hab_amgm (qnormSq3_nonneg w)
      have hrhs : (Real.sqrt (qnormSq3 w) * (qnormSq3 a + qnormSq3 b)) ^ 2 =
          qnormSq3 w * (qnormSq3 a + qnormSq3 b) ^ 2 := by
        linear_combination (qnormSq3 a + qnormSq3 b) ^ 2 * hw_sq
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt (qnormSq3 w) * (qnormSq3 a + qnormSq3 b) :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (qnormSq3_nonneg a) (qnormSq3_nonneg b))
    have habs2 : |2 * qdot3 w (qcross3 a b)| = 2 * |qdot3 w (qcross3 a b)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← habs2, ← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((2 * qdot3 w (qcross3 a b)) ^ 2)
        ≤ Real.sqrt ((Real.sqrt (qnormSq3 w) * (qnormSq3 a + qnormSq3 b)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (qnormSq3 w) * (qnormSq3 a + qnormSq3 b) := Real.sqrt_sq hrhs_nn
  have hlin : qdot3 w (plaqCrossSum z) =
      qdot3 w (qcross3 (z 0) (z 1)) + qdot3 w (qcross3 (z 0) (z 2)) +
      qdot3 w (qcross3 (z 0) (z 3)) + qdot3 w (qcross3 (z 1) (z 2)) +
      qdot3 w (qcross3 (z 1) (z 3)) + qdot3 w (qcross3 (z 2) (z 3)) := by
    unfold qdot3 plaqCrossSum; ring
  have habs6 : |qdot3 w (plaqCrossSum z)| ≤
      |qdot3 w (qcross3 (z 0) (z 1))| + |qdot3 w (qcross3 (z 0) (z 2))| +
      |qdot3 w (qcross3 (z 0) (z 3))| + |qdot3 w (qcross3 (z 1) (z 2))| +
      |qdot3 w (qcross3 (z 1) (z 3))| + |qdot3 w (qcross3 (z 2) (z 3))| := by
    rw [hlin]
    linarith [
      abs_add_le (qdot3 w (qcross3 (z 0) (z 1)) + qdot3 w (qcross3 (z 0) (z 2)) +
        qdot3 w (qcross3 (z 0) (z 3)) + qdot3 w (qcross3 (z 1) (z 2)) +
        qdot3 w (qcross3 (z 1) (z 3))) (qdot3 w (qcross3 (z 2) (z 3))),
      abs_add_le (qdot3 w (qcross3 (z 0) (z 1)) + qdot3 w (qcross3 (z 0) (z 2)) +
        qdot3 w (qcross3 (z 0) (z 3)) + qdot3 w (qcross3 (z 1) (z 2)))
        (qdot3 w (qcross3 (z 1) (z 3))),
      abs_add_le (qdot3 w (qcross3 (z 0) (z 1)) + qdot3 w (qcross3 (z 0) (z 2)) +
        qdot3 w (qcross3 (z 0) (z 3))) (qdot3 w (qcross3 (z 1) (z 2))),
      abs_add_le (qdot3 w (qcross3 (z 0) (z 1)) + qdot3 w (qcross3 (z 0) (z 2)))
        (qdot3 w (qcross3 (z 0) (z 3))),
      abs_add_le (qdot3 w (qcross3 (z 0) (z 1))) (qdot3 w (qcross3 (z 0) (z 2)))]
  have hp01 := hpair (z 0) (z 1)
  have hp02 := hpair (z 0) (z 2)
  have hp03 := hpair (z 0) (z 3)
  have hp12 := hpair (z 1) (z 2)
  have hp13 := hpair (z 1) (z 3)
  have hp23 := hpair (z 2) (z 3)
  simp only [Fin.sum_univ_four]
  linarith

/-- **`SPQV3a` (`onePlaq_axialTree_secondDeriv_lower`):**
    On any unit-quaternion plaquette `U` with `1 - W.a0 ≤ ε_sf` (`0 ≤ ε_sf ≤ 1`),
    `qchord4 (U 0) ≤ 3 √(2 ε_sf)`, and `qchord4 (U 3) ≤ 3 √(2 ε_sf)` (`since U_0 U_1 U_2⁻¹ = W U_3`
    gives `qchord4 P ≤ 4 √(2 ε_sf)`!), the second variation at `t = 0` is bounded below by
    `(1 - ε_sf) ‖plaqFlatCurl ξ‖² - 44 √(2 ε_sf) ∑_{l<4} ‖ξ_l‖²`. -/
theorem onePlaq_axialTree_secondDeriv_lower
    (U : Fin 4 → Quat4) (hU : ∀ l : Fin 4, qnormSq4 (U l) = 1)
    (ξ : Fin 4 → Fin 3 → ℝ) (ε_sf : ℝ) (hε0 : 0 ≤ ε_sf) (hε1 : ε_sf ≤ 1)
    (hplaq : 1 - (plaqBaseHolonomy U).a0 ≤ ε_sf)
    (hax0 : qchord4 (U 0) ≤ 3 * Real.sqrt (2 * ε_sf))
    (hax3 : qchord4 (U 3) ≤ 3 * Real.sqrt (2 * ε_sf)) :
    (1 - ε_sf) * qnormSq3 (plaqFlatCurl ξ) -
        44 * Real.sqrt (2 * ε_sf) * ∑ l : Fin 4, qnormSq3 (ξ l) ≤
      (plaqBaseHolonomy U).a0 * qnormSq3 (plaqCovCurl U ξ) +
        2 * qdot3 (qvec3 (plaqBaseHolonomy U)) (plaqCrossSum (plaqTransportedZ U ξ)) := by
  set s := Real.sqrt (2 * ε_sf)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 2 * ε_sf := Real.sq_sqrt (by positivity)
  set P := qmul4 (qmul4 (U 0) (U 1)) (qconj4 (U 2))
  set W := plaqBaseHolonomy U
  have hP : qnormSq4 P = 1 := by
    dsimp only [P]
    rw [qnormSq4_qmul4, qnormSq4_qmul4, qnormSq4_qconj4, hU 0, hU 1, hU 2]; ring
  have hW : qnormSq4 W = 1 := by
    dsimp only [W, plaqBaseHolonomy]
    rw [qnormSq4_qmul4, qnormSq4_qmul4, qnormSq4_qmul4, qnormSq4_qconj4, qnormSq4_qconj4,
      hU 0, hU 1, hU 2, hU 3]; ring
  have hPW3 : P = qmul4 W (U 3) := by
    dsimp only [P, W, plaqBaseHolonomy]
    simp only [qmul4_assoc]
    have hc : qmul4 (qconj4 (U 3)) (U 3) = qone4 := (qmul4_qconj4_self (U 3) (hU 3)).2
    rw [hc, (qmul4_qone4 _).1]
  have hchW : qchord4 W ≤ s := by
    unfold qchord4; exact Real.sqrt_le_sqrt (by linarith)
  have hchP : qchord4 P ≤ 4 * s := by
    rw [hPW3]
    calc qchord4 (qmul4 W (U 3))
        ≤ qchord4 W + qchord4 (U 3) := qchord4_qmul4_le W (U 3) hW (hU 3)
      _ ≤ s + 3 * s := add_le_add hchW hax3
      _ = 4 * s := by ring
  -- Bound `|W_vec| ≤ s`:
  have hWvec_le : Real.sqrt (qnormSq3 (qvec3 W)) ≤ s := by
    have h1 : qnormSq3 (qvec3 W) ≤ 2 * ε_sf := by
      have hw0 := (qchord4_sq_of_unit W hW).2.2.2
      unfold qnormSq3 qdot3 qvec3
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, mkVec3_zero,
      mkVec3_one, mkVec3_two]
      linarith [sq_nonneg (W.a0 - 1)]
    exact Real.sqrt_le_sqrt h1
  -- Bound cross-product term by `3 * s * S`:
  set z := plaqTransportedZ U ξ
  have hz_norm : ∑ l : Fin 4, qnormSq3 (z l) = ∑ l : Fin 4, qnormSq3 (ξ l) := by
    have h3val : (3 : Fin 4).val = 3 := rfl
    have hneg3 : ∀ v : Fin 3 → ℝ, qnormSq3 (fun a ↦ -v a) = qnormSq3 v := fun _ ↦ by
      unfold qnormSq3 qdot3; ring
    simp only [Fin.sum_univ_four, z, plaqTransportedZ, Fin.val_zero, Fin.val_one, Fin.val_two,
      h3val, hneg3, qad3_normSq_eq (U 0) (hU 0)]
    have hP' : qnormSq3 (qad3 (qmul4 (qmul4 (U 0) (U 1)) (qconj4 (U 2))) (ξ 2)) =
        qnormSq3 (ξ 2) := qad3_normSq_eq P hP (ξ 2)
    have hW' : qnormSq3 (qad3 (plaqBaseHolonomy U) (ξ 3)) = qnormSq3 (ξ 3) :=
      qad3_normSq_eq W hW (ξ 3)
    rw [hP', hW']
  set S := ∑ l : Fin 4, qnormSq3 (ξ l)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ qnormSq3_nonneg (ξ l)
  have hcross_lb : -(3 * s * S) ≤ 2 * qdot3 (qvec3 W) (plaqCrossSum z) := by
    have h1 := two_abs_plaqCross_le_three (qvec3 W) z
    rw [hz_norm] at h1
    have h2 : 3 * Real.sqrt (qnormSq3 (qvec3 W)) * S ≤ 3 * s * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWvec_le (by norm_num)) hS_nn
    have habs2 : |2 * qdot3 (qvec3 W) (plaqCrossSum z)| ≤ 3 * s * S := by
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    exact neg_le_of_abs_le habs2
  -- Bound `W.a0 * ‖ζ_cov‖² ≥ (1 - ε_sf) ‖ζ_flat‖² - 41 * s * S`:
  let d1 : Fin 3 → ℝ := fun a ↦ qad3 (U 0) (ξ 1) a - ξ 1 a
  let d2 : Fin 3 → ℝ := fun a ↦ -(qad3 P (ξ 2) a - ξ 2 a)
  let d3 : Fin 3 → ℝ := fun a ↦ -(qad3 W (ξ 3) a - ξ 3 a)
  let r_err : Fin 3 → ℝ := fun a ↦ d1 a + d2 a + d3 a
  have hrod_sq : ∀ (Q : Quat4) (hQ : qnormSq4 Q = 1) (v : Fin 3 → ℝ) (c : ℝ),
      0 ≤ c → qchord4 Q ≤ c →
      qnormSq3 (fun a ↦ qad3 Q v a - v a) ≤ (2 * c) ^ 2 * qnormSq3 v := by
    intro Q hQ v c hc0 hqc
    have hr := qad3_sub_self_norm_le_two_chord Q hQ v
    have hr2 : Real.sqrt (qnormSq3 (fun a ↦ qad3 Q v a - v a)) ≤
        2 * c * Real.sqrt (qnormSq3 v) :=
      hr.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr2 2
    rw [Real.sq_sqrt (qnormSq3_nonneg _)] at hsq
    have hrhs : (2 * c * Real.sqrt (qnormSq3 v)) ^ 2 = (2 * c) ^ 2 * qnormSq3 v := by
      have hv_sq := Real.sq_sqrt (qnormSq3_nonneg v)
      linear_combination (2 * c) ^ 2 * hv_sq
    linarith
  have hd1 : qnormSq3 d1 ≤ 36 * s ^ 2 * qnormSq3 (ξ 1) := by
    have h := hrod_sq (U 0) (hU 0) (ξ 1) (3 * s) (by positivity) hax0
    linarith
  have hd2 : qnormSq3 d2 ≤ 64 * s ^ 2 * qnormSq3 (ξ 2) := by
    have heq : qnormSq3 d2 = qnormSq3 (fun a ↦ qad3 P (ξ 2) a - ξ 2 a) := by
      unfold qnormSq3 qdot3 d2; ring
    rw [heq]
    have h := hrod_sq P hP (ξ 2) (4 * s) (by positivity) hchP
    linarith
  have hd3 : qnormSq3 d3 ≤ 4 * s ^ 2 * qnormSq3 (ξ 3) := by
    have heq : qnormSq3 d3 = qnormSq3 (fun a ↦ qad3 W (ξ 3) a - ξ 3 a) := by
      unfold qnormSq3 qdot3 d3; ring
    rw [heq]
    have h := hrod_sq W hW (ξ 3) s hs_nn hchW
    linarith
  have hr_cs : qnormSq3 r_err ≤
      104 * (qnormSq3 d1 / 36 + qnormSq3 d2 / 64 + qnormSq3 d3 / 4) := by
    have hpt : ∀ a : Fin 3,
        104 * ((d1 a) ^ 2 / 36 + (d2 a) ^ 2 / 64 + (d3 a) ^ 2 / 4) -
          (d1 a + d2 a + d3 a) ^ 2 =
        (4 * d1 a / 3 - 3 * d2 a / 4) ^ 2 + (d1 a / 3 - 3 * d3 a) ^ 2 +
          (d2 a / 4 - 4 * d3 a) ^ 2 := fun _ ↦ by ring
    have h0 := hpt 0; have h1 := hpt 1; have h2 := hpt 2
    have hn0 : 0 ≤ (4 * d1 0 / 3 - 3 * d2 0 / 4) ^ 2 + (d1 0 / 3 - 3 * d3 0) ^ 2 +
        (d2 0 / 4 - 4 * d3 0) ^ 2 := by positivity
    have hn1 : 0 ≤ (4 * d1 1 / 3 - 3 * d2 1 / 4) ^ 2 + (d1 1 / 3 - 3 * d3 1) ^ 2 +
        (d2 1 / 4 - 4 * d3 1) ^ 2 := by positivity
    have hn2 : 0 ≤ (4 * d1 2 / 3 - 3 * d2 2 / 4) ^ 2 + (d1 2 / 3 - 3 * d3 2) ^ 2 +
        (d2 2 / 4 - 4 * d3 2) ^ 2 := by positivity
    unfold qnormSq3 qdot3 r_err
    linarith
  have hr_le : qnormSq3 r_err ≤ 104 * s ^ 2 * S := by
    have h0_nn := qnormSq3_nonneg (ξ 0)
    have hS_exp : S = qnormSq3 (ξ 0) + qnormSq3 (ξ 1) + qnormSq3 (ξ 2) + qnormSq3 (ξ 3) := by
      dsimp only [S]; simp only [Fin.sum_univ_four]
    have hsum : qnormSq3 d1 / 36 + qnormSq3 d2 / 64 + qnormSq3 d3 / 4 ≤ s ^ 2 * S := by
      rw [hS_exp]
      have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
      nlinarith
    linarith
  have hflat_le : qnormSq3 (plaqFlatCurl ξ) ≤ 4 * S := by
    have hpt : ∀ a : Fin 3,
        4 * ((ξ 0 a) ^ 2 + (ξ 1 a) ^ 2 + (ξ 2 a) ^ 2 + (ξ 3 a) ^ 2) -
          (ξ 0 a + ξ 1 a - ξ 2 a - ξ 3 a) ^ 2 =
        (ξ 0 a - ξ 1 a) ^ 2 + (ξ 0 a + ξ 2 a) ^ 2 + (ξ 0 a + ξ 3 a) ^ 2 +
          (ξ 1 a + ξ 2 a) ^ 2 + (ξ 1 a + ξ 3 a) ^ 2 + (ξ 2 a - ξ 3 a) ^ 2 := fun _ ↦ by ring
    have h0 := hpt 0; have h1 := hpt 1; have h2 := hpt 2
    have hn0 : 0 ≤ (ξ 0 0 - ξ 1 0) ^ 2 + (ξ 0 0 + ξ 2 0) ^ 2 + (ξ 0 0 + ξ 3 0) ^ 2 +
        (ξ 1 0 + ξ 2 0) ^ 2 + (ξ 1 0 + ξ 3 0) ^ 2 + (ξ 2 0 - ξ 3 0) ^ 2 := by positivity
    have hn1 : 0 ≤ (ξ 0 1 - ξ 1 1) ^ 2 + (ξ 0 1 + ξ 2 1) ^ 2 + (ξ 0 1 + ξ 3 1) ^ 2 +
        (ξ 1 1 + ξ 2 1) ^ 2 + (ξ 1 1 + ξ 3 1) ^ 2 + (ξ 2 1 - ξ 3 1) ^ 2 := by positivity
    have hn2 : 0 ≤ (ξ 0 2 - ξ 1 2) ^ 2 + (ξ 0 2 + ξ 2 2) ^ 2 + (ξ 0 2 + ξ 3 2) ^ 2 +
        (ξ 1 2 + ξ 2 2) ^ 2 + (ξ 1 2 + ξ 3 2) ^ 2 + (ξ 2 2 - ξ 3 2) ^ 2 := by positivity
    have hS_exp : S = qnormSq3 (ξ 0) + qnormSq3 (ξ 1) + qnormSq3 (ξ 2) + qnormSq3 (ξ 3) := by
      dsimp only [S]; simp only [Fin.sum_univ_four]
    rw [hS_exp]; unfold qnormSq3 qdot3 plaqFlatCurl; linarith
  have hdot_lb : -(41 * s * S) ≤ 2 * qdot3 (plaqFlatCurl ξ) r_err := by
    have hcs3 : (qdot3 (plaqFlatCurl ξ) r_err) ^ 2 ≤
        qnormSq3 (plaqFlatCurl ξ) * qnormSq3 r_err := by
      have hid : qnormSq3 (plaqFlatCurl ξ) * qnormSq3 r_err -
          (qdot3 (plaqFlatCurl ξ) r_err) ^ 2 = qnormSq3 (qcross3 (plaqFlatCurl ξ) r_err) := by
        unfold qnormSq3 qdot3 qcross3
        dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, mkVec3_zero,
      mkVec3_one, mkVec3_two]; ring
      linarith [qnormSq3_nonneg (qcross3 (plaqFlatCurl ξ) r_err)]
    have hm : qnormSq3 (plaqFlatCurl ξ) * qnormSq3 r_err ≤ (4 * S) * (104 * s ^ 2 * S) :=
      mul_le_mul hflat_le hr_le (qnormSq3_nonneg r_err) (by positivity)
    -- `4 * 4 * 104 = 1664 ≤ 1681 = 41^2`:
    have h1664 : (2 * qdot3 (plaqFlatCurl ξ) r_err) ^ 2 ≤ (41 * s * S) ^ 2 := by
      have hdiff : 0 ≤ (1681 - 1664) * s ^ 2 * S ^ 2 := by positivity
      nlinarith
    have hrhs_nn : 0 ≤ 41 * s * S := mul_nonneg (mul_nonneg (by norm_num) hs_nn) hS_nn
    have habs : |2 * qdot3 (plaqFlatCurl ξ) r_err| ≤ 41 * s * S := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((2 * qdot3 (plaqFlatCurl ξ) r_err) ^ 2)
          ≤ Real.sqrt ((41 * s * S) ^ 2) := Real.sqrt_le_sqrt h1664
        _ = 41 * s * S := Real.sqrt_sq hrhs_nn
    exact neg_le_of_abs_le habs
  have hcov_eq : qnormSq3 (plaqCovCurl U ξ) =
      qnormSq3 (plaqFlatCurl ξ) + 2 * qdot3 (plaqFlatCurl ξ) r_err + qnormSq3 r_err := by
    have h3val : (3 : Fin 4).val = 3 := rfl
    unfold plaqCovCurl plaqTransportedZ plaqFlatCurl qnormSq3 qdot3
    dsimp only [d1, d2, d3, r_err, P, W, Fin.val_zero, Fin.val_one, Fin.val_two, mkVec3_zero,
      mkVec3_one, mkVec3_two]
    simp only [h3val]
    ring
  have hcov_lb : qnormSq3 (plaqFlatCurl ξ) - 41 * s * S ≤ qnormSq3 (plaqCovCurl U ξ) := by
    linarith [qnormSq3_nonneg r_err]
  have hWa0_ge : 1 - ε_sf ≤ W.a0 := by linarith
  have h1e_nn : 0 ≤ 1 - ε_sf := by linarith
  have h1e_le1 : 1 - ε_sf ≤ 1 := by linarith
  have hterm1 : (1 - ε_sf) * qnormSq3 (plaqFlatCurl ξ) - 41 * s * S ≤
      W.a0 * qnormSq3 (plaqCovCurl U ξ) := by
    have hm1 := mul_le_mul_of_nonneg_right hWa0_ge (qnormSq3_nonneg (plaqCovCurl U ξ))
    have hm2 := mul_le_mul_of_nonneg_left hcov_lb h1e_nn
    have hm3 : (1 - ε_sf) * (41 * s * S) ≤ 1 * (41 * s * S) :=
      mul_le_mul_of_nonneg_right h1e_le1 (by positivity)
    linarith
  linarith

/-- Total 6-plaquettes-per-link curvature + axial-tree gauge transport shift
    `6 * 44 * √(2 ε_sf) = 264 * √(2 ε_sf)`. -/
def spqvDeltaTotal (ε_sf : ℝ) : ℝ :=
  6 * 44 * Real.sqrt (2 * ε_sf)

/-- **`SPQV3b` (`spqv_rational_sqrt_thresholds`):**
    At `ε_sf = 1 / 800000000` (`√(2 ε_sf) = 1 / 20000`) and `β_std ≥ 1.4 × 10¹⁰`, proves
    `spqvDeltaTotal < 1 / 36`, curved fibre floor `> 1 / 18`, and `GD2` tail `< 1 / (80 e)`. -/
theorem spqv_rational_sqrt_thresholds
    (β_std : ℝ) (hβ : 14000000000 ≤ β_std) :
    Real.sqrt (2 * ((1 : ℝ) / 800000000)) = 1 / 20000 ∧
    spqvDeltaTotal ((1 : ℝ) / 800000000) < 1 / 36 ∧
    (1 : ℝ) / 18 < (1 - (1 : ℝ) / 800000000) * (1 / 9) -
      spqvDeltaTotal ((1 : ℝ) / 800000000) ∧
    96 * (16 * Real.exp (-(3 / 4) * β_std * ((1 : ℝ) / 800000000))) <
      1 / (80 * Real.exp 1) := by
  have hsq : Real.sqrt (2 * ((1 : ℝ) / 800000000)) = 1 / 20000 := by
    rw [show (2 : ℝ) * ((1 : ℝ) / 800000000) = (1 / 20000 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hdel : spqvDeltaTotal ((1 : ℝ) / 800000000) = 33 / 2500 := by
    unfold spqvDeltaTotal; rw [hsq]; norm_num
  refine ⟨hsq, by rw [hdel]; norm_num, by rw [hdel]; norm_num, ?_⟩
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow47 : (122880 : ℝ) ^ 4 < (Real.exp 1) ^ 47 := by
    have hnum : (122880 : ℝ) ^ 4 < (2718 / 1000 : ℝ) ^ 47 := by norm_num
    exact hnum.trans (pow_lt_pow_left₀ he (by norm_num) (by norm_num))
  have hexp47 : (Real.exp 1) ^ 47 = (Real.exp (47 / 4 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  rw [hexp47] at hpow47
  have h122_lt : (122880 : ℝ) < Real.exp (47 / 4 : ℝ) := by
    by_contra hge
    push Not at hge
    linarith [pow_le_pow_left₀ (Real.exp_pos _).le hge 4]
  have hprod_lt : (122880 : ℝ) * Real.exp 1 < Real.exp (51 / 4 : ℝ) := by
    have h51 : Real.exp (51 / 4 : ℝ) = Real.exp (47 / 4 : ℝ) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [h51]
    exact mul_lt_mul_of_pos_right h122_lt (Real.exp_pos 1)
  have hexp_ge : Real.exp (51 / 4 : ℝ) ≤
      Real.exp ((3 / 4 : ℝ) * β_std * ((1 : ℝ) / 800000000)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlt : (122880 : ℝ) * Real.exp 1 <
      Real.exp ((3 / 4 : ℝ) * β_std * ((1 : ℝ) / 800000000)) :=
    hprod_lt.trans_le hexp_ge
  have hneg : -(3 / 4 : ℝ) * β_std * ((1 : ℝ) / 800000000) =
      -((3 / 4 : ℝ) * β_std * ((1 : ℝ) / 800000000)) := by ring
  rw [hneg, Real.exp_neg]
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : (Real.exp ((3 / 4 : ℝ) * β_std * ((1 : ℝ) / 800000000)))⁻¹ <
      ((122880 : ℝ) * Real.exp 1)⁻¹ :=
    inv_strictAnti₀ (by positivity) hlt
  have hrew : 96 * (16 * (Real.exp ((3 / 4 : ℝ) * β_std * ((1 : ℝ) / 800000000)))⁻¹) <
      96 * (16 * ((122880 : ℝ) * Real.exp 1)⁻¹) := by linarith
  have hrhs_eq : 96 * (16 * ((122880 : ℝ) * Real.exp 1)⁻¹) = 1 / (80 * Real.exp 1) := by
    field_simp [he1_pos.ne']; ring
  linarith

/-- **`SPQV3c` (`spqv_rational_sqrt_thresholds_and_cshm_weld`):**
    Welds `SPQV3b` directly into `CSHM1b` (`allM0_curved_fibre_one_eighteenth_floor`). -/
theorem spqv_rational_sqrt_thresholds_and_cshm_weld
    {B Nbr P F₀ : Type*} [Fintype B] [Fintype Nbr] [Fintype P] [Fintype F₀]
    (D₀ Y : P → F₀ → ℝ) (D_nbr : Nbr → P → F₀ → ℝ)
    (nbr : B → Nbr → B) (curl : B → P → ℝ) (c_fib : B → F₀ → ℝ) (Q_curv : B → ℝ)
    (hcurl : ∀ (b : B) (p : P),
      curl b p =
        ∑ i : F₀, D₀ p i * c_fib b i +
          ∑ r : Nbr, ∑ j : F₀, D_nbr r p j * c_fib (nbr b r) j)
    (horth : ∀ (r : Nbr) (j i : F₀), ∑ p : P, D_nbr r p j * Y p i = 0)
    (hpsd : ∀ c₀ : F₀ → ℝ,
      (1 / 9 : ℝ) * ∑ i : F₀, (c₀ i) ^ 2 ≤
        ∑ i : F₀, ∑ j : F₀, c₀ i * cshmDualMatrix D₀ Y i j * c₀ j)
    (hcurv : ∀ b : B,
      (1 - (1 / 800000000 : ℝ)) * (∑ p : P, (curl b p) ^ 2) -
        spqvDeltaTotal (1 / 800000000 : ℝ) * (∑ i : F₀, (c_fib b i) ^ 2) ≤ Q_curv b) :
    (1 / 18 : ℝ) * ∑ b : B, ∑ i : F₀, (c_fib b i) ^ 2 ≤ ∑ b : B, Q_curv b := by
  have hth := spqv_rational_sqrt_thresholds 14000000000 le_rfl
  exact allM0_curved_fibre_one_eighteenth_floor D₀ Y D_nbr nbr curl c_fib Q_curv
    (by norm_num) hth.2.1.le hcurl horth hpsd hcurv

/-- **`SPQV4` (`flatPlaq_vs_antipodalPlaq_secondDeriv_control`):**
    Two-sided control pairing 4D `SU2Group` Haar normalization `linkHaar4D SU2Group (cube4 2) = 1`
    with exact positive flat curvature `+‖plaqFlatCurl ξ‖²` at `U = (+1, +1, +1, +1)` versus
    negative antipodal curvature `-‖plaqFlatCurl ξ‖²` at `U = (-1, +1, +1, +1)`. -/
theorem flatPlaq_vs_antipodalPlaq_secondDeriv_control :
    linkHaar4D SU2Group (cube4 2) Set.univ = 1 ∧
    (∀ ξ : Fin 4 → Fin 3 → ℝ,
      HasDerivAt (plaqDeficitFirstDeriv (fun _ ↦ qone4) ξ) (qnormSq3 (plaqFlatCurl ξ)) 0) ∧
    (∀ ξ : Fin 4 → Fin 3 → ℝ,
      HasDerivAt (plaqDeficitFirstDeriv
        (fun l ↦ if l.val = 0 then ⟨-1, 0, 0, 0⟩ else qone4) ξ)
        (-qnormSq3 (plaqFlatCurl ξ)) 0) := by
  refine ⟨measure_univ, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · have h := plaqDeficitFirstDeriv_hasDerivAt_zero (fun _ ↦ qone4)
      (fun _ ↦ by unfold qnormSq4 qone4; norm_num) ξ
    refine h.congr_deriv ?_
    have hAd1 : ∀ v : Fin 3 → ℝ, qad3 qone4 v = v := fun v ↦ by
      refine vec3_ext ?_ ?_ ?_ <;>
        (simp only [qad3, qvec3, qmul4, qpure4, qconj4, qone4, mkVec3_zero, mkVec3_one,
          mkVec3_two]
         ring)
    have hW1 : plaqBaseHolonomy (fun _ : Fin 4 ↦ qone4) = qone4 := by
      ext <;> (simp only [plaqBaseHolonomy, qmul4, qconj4, qone4]; ring)
    have hP1 : qmul4 (qmul4 qone4 qone4) (qconj4 qone4) = qone4 := by
      ext <;> (simp only [qmul4, qconj4, qone4]; ring)
    have hcov : plaqCovCurl (fun _ : Fin 4 ↦ qone4) ξ = plaqFlatCurl ξ := by
      have h3val : (3 : Fin 4).val = 3 := rfl
      funext a
      simp only [plaqCovCurl, plaqTransportedZ, plaqFlatCurl, Fin.val_zero, Fin.val_one,
        Fin.val_two, h3val, hW1, hP1, hAd1]
      ring
    rw [hW1, hcov]
    simp only [qone4, qdot3, qvec3, mkVec3_zero, mkVec3_one, mkVec3_two]
    ring
  · let U_anti : Fin 4 → Quat4 := fun l ↦ if l.val = 0 then ⟨-1, 0, 0, 0⟩ else qone4
    have hUa : ∀ l : Fin 4, qnormSq4 (U_anti l) = 1 := fun l ↦ by
      fin_cases l <;> simp [U_anti, qnormSq4, qone4]
    have h := plaqDeficitFirstDeriv_hasDerivAt_zero U_anti hUa ξ
    refine h.congr_deriv ?_
    have hU0 : U_anti 0 = ⟨-1, 0, 0, 0⟩ := by simp [U_anti]
    have hU1 : U_anti 1 = qone4 := by simp [U_anti]
    have hU2 : U_anti 2 = qone4 := by simp [U_anti]
    have hU3 : U_anti 3 = qone4 := by simp [U_anti]
    have hAdm : ∀ v : Fin 3 → ℝ, qad3 (⟨-1, 0, 0, 0⟩ : Quat4) v = v := fun v ↦ by
      refine vec3_ext ?_ ?_ ?_ <;>
        (simp only [qad3, qvec3, qmul4, qpure4, qconj4, mkVec3_zero, mkVec3_one, mkVec3_two]
         ring)
    have hWa : plaqBaseHolonomy U_anti = ⟨-1, 0, 0, 0⟩ := by
      ext <;> (simp only [plaqBaseHolonomy, hU0, hU1, hU2, hU3, qmul4, qconj4, qone4]; ring)
    have hPa : qmul4 (qmul4 (U_anti 0) (U_anti 1)) (qconj4 (U_anti 2)) = ⟨-1, 0, 0, 0⟩ := by
      ext <;> (simp only [hU0, hU1, hU2, qmul4, qconj4, qone4]; ring)
    have hz1 : ∀ v : Fin 3 → ℝ, qad3 (U_anti 0) v = v := fun v ↦ by rw [hU0]; exact hAdm v
    have hcov : plaqCovCurl U_anti ξ = plaqFlatCurl ξ := by
      have h3val : (3 : Fin 4).val = 3 := rfl
      funext a
      simp only [plaqCovCurl, plaqTransportedZ, plaqFlatCurl, Fin.val_zero, Fin.val_one,
        Fin.val_two, h3val, hWa, hPa, hz1, hAdm]
      ring
    rw [hWa, hcov]
    simp only [qdot3, qvec3, mkVec3_zero, mkVec3_one, mkVec3_two]
    ring

end

end Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D
