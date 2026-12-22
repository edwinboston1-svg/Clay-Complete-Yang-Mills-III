/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneLoopCurvatureMatchingOfTheCentredWilsonStep4D
import Aperanton.LocalAngularCancellationForWilsonInsertions4D
import Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
import Aperanton.IntegratedSliceStiffnessTwoLoopStep4D
import Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
import Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
import Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
import Aperanton.BoxIterIntegralProductMeasureBridge4D
import Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

/-!
# Connected curvature of the Wilson interaction at two loops

Keep the order of the four matrices around each plaquette. An insertion at a
link acts inside that link's exponential. Iteration counts all placements,
including repeated hits, with their multiplicities.

* The connected term at order 1/κ includes the Haar density and the
  derivatives of the normalized staples. The sharpness can be fixed or
  proportional to κ. In the latter case the radial correction follows
  from the differential equation for the SU(2) character mean.
* For the centered integral, `sharp_curvature_bound` gives the quartic
  error in background amplitude. `sharp_derivative` controls the error
  in each background derivative at order 1/κ².
* For the uncentered integral, keep the fine chart fixed. The variance of
  the induced current contributes to the classical term and to both loop
  coefficients. `unforced_two_loop` gives all three by contractions in
  the measure of the quadratic action on the cube.
* `wilson_classical_positive` proves strict positivity for every nonzero
  probe. `wave_matching` matches the uncentered curvature at consecutive
  periodic sizes for the same cosine as in the one-loop calculation.

The bounds are uniform in sufficiently large κ at fixed finite lattice,
fixed integration radius in rescaled coordinates and fixed sharpness
parameter. The shifts `upward n α R j` retain their size and radius
dependence.
-/

namespace Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D

open Finset Filter Topology Matrix MeasureTheory
open scoped ComplexConjugate Matrix.Norms.Frobenius ContDiff
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.OneLoopCurvatureMatchingOfTheCentredWilsonStep4D

set_option autoImplicit false
noncomputable section

/-! ## Ordered insertions -/

abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Four (d : ℕ) := Fin 4 → Square d
abbrev Counts := Fin 4 → ℕ

def advance (k : Counts) (i : Fin 4) : Counts := fun j ↦ if j = i then k j + 1 else k j

section Ordered

variable {d : ℕ}

def readTrace (P : Square d) : Square d →ₗ[ℝ] ℝ where
  toFun := fun A ↦ (Matrix.trace (A * P)).re
  map_add' := by intros; rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  map_smul' := by
    intros
    simp only [Algebra.smul_mul_assoc, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      RingHom.id_apply, smul_eq_mul]

def factor (A X B : Square d) (n : ℕ) (t : ℝ) :=
  A * (NormedSpace.exp (t • X) * X ^ n) * B

theorem factor_deriv (A X B : Square d) (n : ℕ) (t : ℝ) :
    HasDerivAt (factor A X B n) (factor A X B (n + 1) t) t := by
  have h := (((hasDerivAt_exp_smul_const X t).mul_const (X ^ n)).const_mul A).mul_const B
  refine h.congr_deriv ?_
  simp only [factor, pow_succ', Matrix.mul_assoc]
  rfl

def word (A X B : Four d) (P : Square d) (k : Counts) (t : ℝ) : ℝ :=
  let W := fun i ↦ factor (A i) (X i) (B i) (k i) t
  (Matrix.trace (W 0 * W 1 * W 2 * W 3 * P)).re

theorem word_deriv (A X B : Four d) (P : Square d) (k : Counts) (t : ℝ) :
    HasDerivAt (word A X B P k) (∑ i, word A X B P (advance k i) t) t := by
  have h (i : Fin 4) := factor_deriv (A i) (X i) (B i) (k i) t
  have hd := (((h 0).mul (h 1)).mul (h 2)).mul (h 3)
  let L := LinearMap.toContinuousLinearMap (readTrace P)
  refine (L.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
  change (Matrix.trace (_ * P)).re = _
  simp [word, advance, Fin.sum_univ_four, Matrix.add_mul,
    Matrix.trace_add, Complex.add_re]

def placements (f : Counts → ℝ) : ℕ → Counts → ℝ
  | 0, k => f k
  | n + 1, k => ∑ i, placements f n (advance k i)

def wordDeriv (A X B : Four d) (P : Square d) (n : ℕ) (k : Counts) (t : ℝ) :=
  placements (fun j ↦ word A X B P j t) n k

theorem next_word (A X B : Four d) (P : Square d) (n : ℕ) (k : Counts) (t : ℝ) :
    HasDerivAt (wordDeriv A X B P n k) (wordDeriv A X B P (n + 1) k t) t := by
  induction n generalizing k with
  | zero => exact word_deriv A X B P k t
  | succ n ih =>
    exact HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) ↦ ih (advance k i))

theorem word_iterated (A X B : Four d) (P : Square d) (n : ℕ) (k : Counts) :
    iteratedDeriv n (word A X B P k) = wordDeriv A X B P n k := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t ↦ (next_word A X B P n k t).deriv

def monomial (A X B : Four d) (P : Square d) (k : Counts) :=
  let W := fun i ↦ A i * X i ^ k i * B i
  (Matrix.trace (W 0 * W 1 * W 2 * W 3 * P)).re

def vertex (A X B : Four d) (P : Square d) (n : ℕ) :=
  placements (monomial A X B P) n 0 / n.factorial

theorem word_zero (A X B : Four d) (P : Square d) (k : Counts) :
    word A X B P k 0 = monomial A X B P k := by
  simp only [word, factor, zero_smul, NormedSpace.exp_zero, one_mul, monomial]

theorem vertex_eq (A X B : Four d) (P : Square d) (n : ℕ) :
    iteratedDeriv n (word A X B P 0) 0 / n.factorial = vertex A X B P n := by
  simp only [word_iterated, wordDeriv, word_zero, vertex]

end Ordered

section Homogeneity

variable {d : ℕ}

theorem word_scale (A X B : Four d) (P : Square d) (r t : ℝ) :
    word A (r • X) B P 0 t = word A X B P 0 (r * t) := by
  simp only [word, factor, Pi.smul_apply, Pi.zero_apply, pow_zero, mul_one, smul_smul, mul_comm t r]

theorem wordDeriv_scale (A X B : Four d) (P : Square d) (r : ℝ) (n : ℕ) (t : ℝ) :
    wordDeriv A (r • X) B P n 0 t = r ^ n * wordDeriv A X B P n 0 (r * t) := by
  induction n generalizing t with
  | zero => rw [pow_zero, one_mul]; exact word_scale A X B P r t
  | succ n ih =>
    have hh : HasDerivAt (fun u : ℝ ↦ r * u) r t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul r
    have hd := ((next_word A X B P n 0 (r * t)).comp t hh).const_mul (r ^ n)
    have he : wordDeriv A (r • X) B P n 0 =
        fun u ↦ r ^ n * wordDeriv A X B P n 0 (r * u) := funext ih
    have hd' := next_word A (r • X) B P n 0 t
    rw [he] at hd'
    exact (hd'.unique hd).trans (by ring)

theorem vertex_scale (A X B : Four d) (P : Square d) (r : ℝ) (n : ℕ) :
    vertex A (r • X) B P n = r ^ n * vertex A X B P n := by
  rw [← vertex_eq, ← vertex_eq, word_iterated, word_iterated, wordDeriv_scale, mul_zero]
  ring

theorem vertex_neg (A X B : Four d) (P : Square d) (n : ℕ) :
    vertex A (-X) B P n = (-1 : ℝ) ^ n * vertex A X B P n := by
  simpa only [neg_one_smul] using vertex_scale A X B P (-1) n

theorem vertex_add_trace (A X B : Four d) (P Q : Square d) (n : ℕ) :
    vertex A X B (P + Q) n = vertex A X B P n + vertex A X B Q n := by
  have h (j : ℕ) (k : Counts) :
      placements (monomial A X B (P + Q)) j k =
        placements (monomial A X B P) j k + placements (monomial A X B Q) j k := by
    induction j generalizing k with
    | zero => simp only [placements, monomial, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    | succ j ih => simp only [placements, ih, Finset.sum_add_distrib]
  rw [vertex, vertex, vertex, h, add_div]

end Homogeneity

/-! ## Smooth dependence of the insertions on the background and the fluctuation -/

section Smooth

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_trace {W : E → Square d} (hw : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun x ↦ (Matrix.trace (W x)).re) := by
  let L := LinearMap.toContinuousLinearMap (readTrace (1 : Square d))
  have he : (fun x ↦ (Matrix.trace (W x)).re) = L ∘ W := by
    ext x
    change _ = (Matrix.trace (W x * 1)).re
    rw [mul_one]
  rw [he]
  exact L.contDiff.comp hw

theorem smooth_placements {F : E → Counts → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ fun x ↦ F x k) (n : ℕ) (k : Counts) :
    ContDiff ℝ ∞ (fun x ↦ placements (F x) n k) := by
  induction n generalizing k with
  | zero => exact hf k
  | succ n ih => exact ContDiff.sum fun i (_ : i ∈ Finset.univ) ↦ ih (advance k i)

theorem smooth_vertex {A X B : E → Four d} {P : E → Square d}
    (ha : ∀ i, ContDiff ℝ ∞ (fun x ↦ A x i))
    (hx : ∀ i, ContDiff ℝ ∞ (fun x ↦ X x i))
    (hb : ∀ i, ContDiff ℝ ∞ (fun x ↦ B x i))
    (hp : ContDiff ℝ ∞ P) (n : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ vertex (A x) (X x) (B x) (P x) n) := by
  have h (k : Counts) : ContDiff ℝ ∞ (fun x ↦ monomial (A x) (X x) (B x) (P x) k) := by
    have hw (i : Fin 4) : ContDiff ℝ ∞ (fun x ↦ A x i * X x i ^ k i * B x i) :=
      ((ha i).mul ((hx i).pow _)).mul (hb i)
    exact smooth_trace (((((hw 0).mul (hw 1)).mul (hw 2)).mul (hw 3)).mul hp)
  exact (smooth_placements (F := fun x ↦ monomial (A x) (X x) (B x) (P x)) h n 0).div_const _

end Smooth

/-! ## Derivatives of the actual Wilson plaquette -/

section Plaquette

variable {d : ℕ} {N : Fin 4 → ℕ}

def plaqVertex (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Square d)
    (p : Plaquette4D N) (n : ℕ) :=
  -vertex 1 (plaqBaseTransportedLinks U X p) 1 (plaquetteHolonomy4D U p).1 n

theorem deficit_as_word (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Square d) (hX : ∀ e, (X e)ᴴ = -X e) (p : Plaquette4D N) :
    wilsonPlaqDeficitCurve U X hX p = fun t ↦
      (d : ℝ) - word 1 (plaqBaseTransportedLinks U X p) 1 (plaquetteHolonomy4D U p).1 0 t := by
  funext t
  simp only [wilsonPlaqDeficitCurve, plaqRightExpHolonomy_eq_leftTransport_mul, word, factor,
    Pi.one_apply, Pi.zero_apply, pow_zero, mul_one, one_mul]

theorem plaqVertex_eq (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Square d) (hX : ∀ e, (X e)ᴴ = -X e) (p : Plaquette4D N)
    {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (wilsonPlaqDeficitCurve U X hX p) 0 / n.factorial =
      plaqVertex U X p n := by
  rw [deficit_as_word, iteratedDeriv_const_sub hn, iteratedDeriv_neg,
    neg_div, vertex_eq, plaqVertex]

theorem plaqVertex_scale (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Square d) (p : Plaquette4D N) (r : ℝ) (n : ℕ) :
    plaqVertex U (r • X) p n = r ^ n * plaqVertex U X p n := by
  have h : plaqBaseTransportedLinks U (r • X) p =
      r • plaqBaseTransportedLinks U X p :=
    funext fun i ↦ plaqBaseTransportedLinks_smul U r X p i
  rw [plaqVertex, plaqVertex, h, vertex_scale, mul_neg]

theorem plaqVertex_two (θ : Link4D N → ℝ) (u : Link4D N → ℂ) (v : Link4D N → ℝ)
    (p : Plaquette4D N) :
    plaqVertex (unit ∘ θ) (leftCoordinates θ u v) p 2 =
      plaquetteForm (flux θ p) (chargedLinks θ u p) (neutralLinks v p) := by
  rw [← plaqVertex_eq _ _ (left_skew θ u v) _ (by decide)]
  have h := diagonal_hessian θ u v p
  have hd (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_zero]
  rw [hd, h]
  norm_num [Nat.factorial]

theorem plaqVertex_three (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Square d) (hX : ∀ e, (X e)ᴴ = -X e) (p : Plaquette4D N) :
    iteratedDeriv 3 (wilsonPlaqDeficitCurve U X hX p) 0 =
      6 * plaqVertex U X p 3 := by
  rw [← plaqVertex_eq _ _ hX _ (by decide)]
  norm_num [Nat.factorial]
  ring

theorem plaqVertex_four (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Square d) (hX : ∀ e, (X e)ᴴ = -X e) (p : Plaquette4D N) :
    iteratedDeriv 4 (wilsonPlaqDeficitCurve U X hX p) 0 =
      24 * plaqVertex U X p 4 := by
  rw [← plaqVertex_eq _ _ hX _ (by decide)]
  norm_num [Nat.factorial]
  ring

variable [∀ j, NeZero (N j)]

def actionVertex (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Square d) (n : ℕ) :=
  ∑ p : Plaquette4D N, plaqVertex U X p n

theorem actionVertex_scale (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Square d) (r : ℝ) (n : ℕ) :
    actionVertex U (r • X) n = r ^ n * actionVertex U X n := by
  simp only [actionVertex, plaqVertex_scale, Finset.mul_sum]

end Plaquette

/-! ## Diagonal backgrounds in all three tangent directions -/

section Diagonal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Fin 4 → ℕ}

theorem smooth_matrix {d : ℕ} {A : E → Square d}
    (ha : ∀ i j, ContDiff ℝ ∞ (fun x ↦ A x i j)) : ContDiff ℝ ∞ A := by
  let L : (Fin d → Fin d → ℂ) →ₗ[ℝ] Square d := (Matrix.ofLinearEquiv ℝ).toLinearMap
  have h : ContDiff ℝ ∞ (fun x i j ↦ A x i j) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr (ha i)
  exact L.toContinuousLinearMap.contDiff.comp h

theorem smooth_algebra {u : E → ℂ} {v : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun x ↦ algebra (u x) (v x)) := by
  have hr : ContDiff ℝ ∞ (fun x ↦ (v x : ℂ)) := Complex.ofRealCLM.contDiff.comp hv
  have hu' : ContDiff ℝ ∞ (fun x ↦ conj (u x)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hu
  apply smooth_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact hr.mul contDiff_const
  · exact hu'.neg
  · exact hu
  · exact hr.neg.mul contDiff_const

theorem smooth_diagonal {t : E → ℝ} (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun x ↦ diagonal (t x)) := by
  have hr : ContDiff ℝ ∞ (fun x ↦ (t x : ℂ)) := Complex.ofRealCLM.contDiff.comp ht
  simp_rw [diagonal_entries]
  apply smooth_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact (hr.mul contDiff_const).cexp
  · exact contDiff_const
  · exact contDiff_const
  · exact (hr.neg.mul contDiff_const).cexp

theorem smooth_twist {u : E → ℂ} {t : E → ℝ} (ht : ContDiff ℝ ∞ t)
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (fun x ↦ twist (t x) (u x)) := by
  have hr : ContDiff ℝ ∞ (fun x ↦ (t x : ℂ)) := Complex.ofRealCLM.contDiff.comp ht
  exact ((contDiff_const.mul hr).mul contDiff_const).cexp.mul hu

variable {θ : E → Link4D N → ℝ} {u : E → Link4D N → ℂ} {v : E → Link4D N → ℝ}

theorem smooth_flux (hθ : ∀ e, ContDiff ℝ ∞ (fun x ↦ θ x e)) (p : Plaquette4D N) :
    ContDiff ℝ ∞ (fun x ↦ flux (θ x) p) :=
  (((hθ (sides p 0)).add (hθ (sides p 1))).sub (hθ (sides p 2))).sub (hθ (sides p 3))

theorem smooth_charged (hθ : ∀ e, ContDiff ℝ ∞ (fun x ↦ θ x e))
    (hu : ∀ e, ContDiff ℝ ∞ (fun x ↦ u x e)) (p : Plaquette4D N) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x ↦ chargedLinks (θ x) (u x) p i) := by
  fin_cases i
  · exact hu (sides p 0)
  · exact smooth_twist (hθ (sides p 0)) (hu (sides p 1))
  · exact (smooth_twist (((hθ (sides p 0)).add (hθ (sides p 1))).sub (hθ (sides p 2)))
      (hu (sides p 2))).neg
  · exact (smooth_twist (smooth_flux hθ p) (hu (sides p 3))).neg

theorem smooth_neutral (hv : ∀ e, ContDiff ℝ ∞ (fun x ↦ v x e)) (p : Plaquette4D N)
    (i : Fin 4) : ContDiff ℝ ∞ (fun x ↦ neutralLinks (v x) p i) := by
  fin_cases i
  · exact hv (sides p 0)
  · exact hv (sides p 1)
  · exact (hv (sides p 2)).neg
  · exact (hv (sides p 3)).neg

def diagonalVertex (a : Link4D N → ℝ) (w : Link4D N → ℂ) (z : Link4D N → ℝ)
    (p : Plaquette4D N) (n : ℕ) :=
  -vertex 1 (fun i ↦ algebra (chargedLinks a w p i) (neutralLinks z p i)) 1
    (diagonal (flux a p)) n

theorem diagonalVertex_eq (a : Link4D N → ℝ) (w : Link4D N → ℂ)
    (z : Link4D N → ℝ) (p : Plaquette4D N) (n : ℕ) :
    diagonalVertex a w z p n = plaqVertex (unit ∘ a) (leftCoordinates a w z) p n := by
  have h := funext (transported_coordinates a w z p)
  rw [plaqVertex, diagonal_flux, h]
  rfl

theorem smooth_diagonalVertex (hθ : ∀ e, ContDiff ℝ ∞ (fun x ↦ θ x e))
    (hu : ∀ e, ContDiff ℝ ∞ (fun x ↦ u x e))
    (hv : ∀ e, ContDiff ℝ ∞ (fun x ↦ v x e)) (p : Plaquette4D N) (n : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ diagonalVertex (θ x) (u x) (v x) p n) :=
  (smooth_vertex (A := fun _ ↦ (1 : Four 2)) (B := fun _ ↦ 1)
    (X := fun x i ↦ algebra (chargedLinks (θ x) (u x) p i) (neutralLinks (v x) p i))
    (fun _ ↦ contDiff_const) (fun i ↦ smooth_algebra (smooth_charged hθ hu p i)
      (smooth_neutral hv p i)) (fun _ ↦ contDiff_const) (smooth_diagonal (smooth_flux hθ p)) n).neg

end Diagonal

/-! ## Reversing the background by complex conjugation -/

def mirror (d : ℕ) : Square d →+* Square d := (starRingEnd ℂ).mapMatrix

theorem mirror_trace {d : ℕ} (P : Square d) :
    (Matrix.trace (mirror d P)).re = (Matrix.trace P).re := by
  change (Matrix.trace (P.map (starRingEnd ℂ))).re = _
  rw [← AddMonoidHom.map_trace, Complex.conj_re]

theorem vertex_mirror {d : ℕ} (X : Four d) (P : Square d) (n : ℕ) :
    vertex 1 (mirror d ∘ X) 1 (mirror d P) n = vertex 1 X 1 P n := by
  have h : monomial 1 (mirror d ∘ X) 1 (mirror d P) = monomial 1 X 1 P := by
    funext k
    simp only [monomial, Pi.one_apply, one_mul, mul_one, Function.comp_apply, ← map_pow,
      ← map_mul, mirror_trace]
  rw [vertex, vertex, h]

theorem algebra_mirror (u : ℂ) (v : ℝ) :
    algebra (conj u) (-v) = mirror 2 (algebra u v) := by
  change _ = (algebra u v).map (starRingEnd ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [algebra]

theorem diagonal_mirror (t : ℝ) : diagonal (-t) = mirror 2 (diagonal t) := by
  change _ = (diagonal t).map (starRingEnd ℂ)
  rw [diagonal_entries, diagonal_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← Complex.exp_conj]

theorem twist_mirror (t : ℝ) (u : ℂ) : twist (-t) (conj u) = conj (twist t u) := by
  simp only [twist, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, map_ofNat]
  congr 2
  ring

section Reversal

variable {N : Fin 4 → ℕ}

theorem flux_neg (θ : Link4D N → ℝ) (p : Plaquette4D N) :
    flux (-θ) p = -flux θ p := by
  simp only [flux, Pi.neg_apply]
  ring

theorem charged_mirror (θ : Link4D N → ℝ) (u : Link4D N → ℂ)
    (p : Plaquette4D N) (i : Fin 4) :
    chargedLinks (-θ) (conj ∘ u) p i = conj (chargedLinks θ u p i) := by
  have h (a b c : ℝ) : -a + -b - -c = -(a + b - c) := by ring
  fin_cases i
  · rfl
  · exact twist_mirror (θ (sides p 0)) (u (sides p 1))
  · change -twist (-θ (sides p 0) + -θ (sides p 1) - -θ (sides p 2))
      (conj (u (sides p 2))) = conj (-twist
        (θ (sides p 0) + θ (sides p 1) - θ (sides p 2)) (u (sides p 2)))
    rw [h, twist_mirror, map_neg]
  · change -twist (flux (-θ) p) (conj (u (sides p 3))) =
      conj (-twist (flux θ p) (u (sides p 3)))
    rw [flux_neg, twist_mirror, map_neg]

theorem neutral_neg (v : Link4D N → ℝ) (p : Plaquette4D N) (i : Fin 4) :
    neutralLinks (-v) p i = -neutralLinks v p i := by
  fin_cases i <;> rfl

theorem diagonalVertex_mirror (θ : Link4D N → ℝ) (u : Link4D N → ℂ) (v : Link4D N → ℝ)
    (p : Plaquette4D N) (n : ℕ) :
    diagonalVertex (-θ) (conj ∘ u) (-v) p n = diagonalVertex θ u v p n := by
  simp only [diagonalVertex, charged_mirror, neutral_neg, algebra_mirror, flux_neg,
    diagonal_mirror]
  exact congrArg Neg.neg (vertex_mirror
    (fun i ↦ algebra (chargedLinks θ u p i) (neutralLinks v p i)) (diagonal (flux θ p)) n)

end Reversal

/-! ## Differentiating the connected coefficient on a finite box -/

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D (boxPartition_pos)
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
  (hasDerivAt_boxIterIntegral_param_of_continuous hasDerivAt_boxProbExpect_observable)

abbrev Point (D : ℕ) := Fin D → ℝ
abbrev Family (D : ℕ) := ℝ × Point D → ℝ

section Rates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rate (f : ℝ × E → ℝ) (p : ℝ × E) := fderiv ℝ f p (1, 0)

theorem rate_smooth {f : ℝ × E → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rate f) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

theorem rate_deriv {f : ℝ × E → ℝ} (h : ContDiff ℝ ∞ f) (s : ℝ) (x : E) :
    HasDerivAt (fun t ↦ f (t, x)) (rate f (s, x)) s := by
  have he : HasDerivAt (fun t ↦ (t, x)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
  exact ((contDiff_infty_iff_fderiv.mp h).1 (s, x)).hasFDerivAt.comp_hasDerivAt s he

end Rates

section Box

variable {D : ℕ}

def boxIntegral (R : ℝ) (f : Family D) (s : ℝ) :=
  boxIterIntegral D (-R) R (fun x ↦ f (s, x))

theorem smooth_slice {f : Family D} (h : ContDiff ℝ ∞ f) (s : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ f (s, x)) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem box_deriv {f : Family D} (hf : ContDiff ℝ ∞ f) {R : ℝ} (hr : 0 < R) (s : ℝ) :
    HasDerivAt (boxIntegral R f) (boxIntegral R (rate f) s) s :=
  hasDerivAt_boxIterIntegral_param_of_continuous (by linarith : -R ≤ R) D
    (F := fun t x ↦ f (t, x)) (F' := fun t x ↦ rate f (t, x))
    (fun t ↦ (smooth_slice hf t).continuous) (rate_smooth hf).continuous (rate_deriv hf) s

theorem box_smooth {f : Family D} (hf : ContDiff ℝ ∞ f) {R : ℝ} (hr : 0 < R) :
    ContDiff ℝ ∞ (boxIntegral R f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
      (box_deriv hf hr t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (box_deriv hf hr t).differentiableAt, by simp, ?_⟩
    rw [show deriv (boxIntegral R f) = boxIntegral R (rate f) from
      funext fun t ↦ (box_deriv hf hr t).deriv]
    exact ih (rate_smooth hf)

def mean (R : ℝ) (H F : Family D) (t : ℝ) :=
  boxProbExpect D (-R) R (fun x ↦ H (t, x)) (fun x ↦ F (t, x))

theorem mean_smooth {H F : Family D} (hH : ContDiff ℝ ∞ H)
    (hF : ContDiff ℝ ∞ F) {R : ℝ} (hr : 0 < R) : ContDiff ℝ ∞ (mean R H F) := by
  have hw : ContDiff ℝ ∞ (fun p ↦ Real.exp (-H p)) := hH.neg.exp
  have hz (s : ℝ) : boxIntegral R (fun p ↦ Real.exp (-H p)) s ≠ 0 :=
    (boxPartition_pos (by linarith : -R < R) (smooth_slice hH s).continuous).ne'
  exact (box_smooth (hF.mul hw) hr).div (box_smooth hw hr) hz

def response (R : ℝ) (H F : Family D) (t : ℝ) :=
  mean R H (rate F) t -
    (mean R H (F * rate H) t - mean R H F t * mean R H (rate H) t)

theorem mean_deriv {H F : Family D} (hH : ContDiff ℝ ∞ H)
    (hF : ContDiff ℝ ∞ F) {R : ℝ} (hr : 0 < R) (t : ℝ) :
    HasDerivAt (mean R H F) (response R H F t) t :=
  hasDerivAt_boxProbExpect_observable (by linarith : -R < R) D
    (Φ := fun t x ↦ H (t, x)) (Φ₁ := fun t x ↦ rate H (t, x))
    (g := fun t x ↦ F (t, x)) (g₁ := fun t x ↦ rate F (t, x))
    hH.continuous (rate_smooth hH).continuous hF.continuous (rate_smooth hF).continuous
    (rate_deriv hH) (rate_deriv hF) t

def second (R : ℝ) (H F : Family D) (t : ℝ) :=
  response R H (rate F) t - (response R H (F * rate H) t -
    (response R H F t * mean R H (rate H) t + mean R H F t * response R H (rate H) t))

theorem response_deriv {H F : Family D} (hH : ContDiff ℝ ∞ H)
    (hF : ContDiff ℝ ∞ F) {R : ℝ} (hr : 0 < R) (t : ℝ) :
    HasDerivAt (response R H F) (second R H F t) t :=
  (mean_deriv hH (rate_smooth hF) hr t).sub
    ((mean_deriv hH (hF.mul (rate_smooth hH)) hr t).sub
      ((mean_deriv hH hF hr t).mul (mean_deriv hH (rate_smooth hH) hr t)))

theorem mean_second {H F : Family D} (hH : ContDiff ℝ ∞ H)
    (hF : ContDiff ℝ ∞ F) {R : ℝ} (hr : 0 < R) (t : ℝ) :
    iteratedDeriv 2 (mean R H F) t = second R H F t := by
  have hd : deriv (mean R H F) = response R H F := funext fun s ↦ (mean_deriv hH hF hr s).deriv
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, hd, (response_deriv hH hF hr t).deriv]

end Box

/-! ## Fourth-order bound after vacuum subtraction -/

theorem odd_derivative_zero {f : ℝ → ℝ} (he : ∀ t, f (-t) = f t)
    {n : ℕ} (hn : Odd n) : iteratedDeriv n f 0 = 0 := by
  have h := iteratedDeriv_comp_neg n f 0
  rw [show (fun x ↦ f (-x)) = f from funext he, hn.neg_one_pow, neg_zero,
    neg_one_smul] at h
  linarith only [h]

theorem fourth_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : ∀ t, f (-t) = f t)
    {M : ℝ} (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 4 f x| ≤ M)
    {t : ℝ} (ht : |t| ≤ 1) :
    |f t - f 0 - (1 / 2 : ℝ) * iteratedDeriv 2 f 0 * t ^ 2| ≤ M / 24 * t ^ 4 := by
  by_cases h : 0 = t
  · subst t
    simp
  have h₁ := odd_derivative_zero he (by decide : Odd 1)
  have h₃ := odd_derivative_zero he (by decide : Odd 3)
  have hh (j : ℕ) : iteratedDerivWithin j f (Set.uIcc 0 t) 0 = iteratedDeriv j f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
      ((contDiff_infty.mp hf j).contDiffAt) Set.left_mem_uIcc
  obtain ⟨x, hx, hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    h ((contDiff_infty.mp hf 4).contDiffOn)
  have hxt : x ∈ Set.Icc (-1 : ℝ) 1 := by
    exact ⟨(le_min (by norm_num) (abs_le.mp ht).1).trans hx.1.le,
      hx.2.le.trans (max_le (by norm_num) (abs_le.mp ht).2)⟩
  have htay : taylorWithinEval f 3 (Set.uIcc 0 t) 0 t =
      f 0 + (1 / 2 : ℝ) * iteratedDeriv 2 f 0 * t ^ 2 := by
    rw [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, taylorWithinEval_succ,
      taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hh, hh, hh]
    norm_num [h₁, h₃, Nat.factorial, smul_eq_mul]
    ring
  rw [htay, sub_zero] at hr
  rw [sub_sub, hr, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
  norm_num [Nat.factorial]
  linarith only [mul_le_mul_of_nonneg_right (hb x hxt) (by positivity : 0 ≤ t ^ 4)]

theorem even_expansion {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : ∀ t, f (-t) = f t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      |f t - f 0 - (1 / 2 : ℝ) * iteratedDeriv 2 f 0 * t ^ 2| ≤ C * t ^ 4 := by
  have hc : Continuous (iteratedDeriv 4 f) :=
    (contDiff_infty.mp hf 4).continuous_iteratedDeriv' 4
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|M| / 24, by positivity, fun t ht ↦ fourth_bound hf he (fun x hx ↦ ?_) ht⟩
  rw [← Real.norm_eq_abs]
  exact (hM x hx).trans (le_abs_self M)

/-! ## Invariance of the fluctuation box under a separate sign at each coordinate -/

def flip {D : ℕ} (J : Fin D → Bool) (x : Point D) : Point D :=
  fun i ↦ if J i then -x i else x i

theorem box_flip (R : ℝ) : ∀ (D : ℕ) (J : Fin D → Bool) (f : Point D → ℝ),
    boxIterIntegral D (-R) R (fun x ↦ f (flip J x)) = boxIterIntegral D (-R) R f
  | 0, J, f => by
    have h : flip J Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp only [boxIterIntegral, h]
  | D + 1, J, f => by
    let k : Fin D → Bool := fun i ↦ J i.succ
    let s : ℝ → ℝ := fun t ↦ if J 0 then -t else t
    have e (t : ℝ) (x : Point D) :
        flip J (Fin.cons t x) = Fin.cons (s t) (flip k x) := by
      funext i
      cases i using Fin.cases <;> rfl
    have h (t : ℝ) : boxIterIntegral D (-R) R (fun x ↦ f (flip J (Fin.cons t x))) =
        boxIterIntegral D (-R) R (fun x ↦ f (Fin.cons (s t) x)) := by
      simp_rw [e]
      exact box_flip R D k (fun x ↦ f (Fin.cons (s t) x))
    rw [boxIterIntegral, boxIterIntegral]
    simp_rw [h]
    cases hJ : J 0
    · simp only [s, hJ, Bool.false_eq_true, ↓reduceIte]
    · simp only [s, hJ, ↓reduceIte]
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ boxIterIntegral D (-R) R (fun x ↦ f (Fin.cons u x))) (a := -R) (b := R)

def Reflects {D : ℕ} (J : Fin D → Bool) (f : Family D) : Prop :=
  ∀ t x, f (-t, flip J x) = f (t, x)

theorem mean_even {D : ℕ} {J : Fin D → Bool} {H F : Family D}
    (hH : Reflects J H) (hF : Reflects J F) (R t : ℝ) :
    mean R H F (-t) = mean R H F t := by
  unfold mean boxProbExpect
  rw [← box_flip R D J (fun x ↦ F (-t, x) * Real.exp (-H (-t, x))),
    ← box_flip R D J (fun x ↦ Real.exp (-H (-t, x)))]
  simp_rw [hH t, hF t]

open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
  (boxProbExpect_even_odd_eq_zero)
open Aperanton.IntegratedSliceStiffnessTwoLoopStep4D
  (boxParity_backgroundSubtracted_freeEnergy_twoLoop_le)

section Connected

variable {D : ℕ}

def connected (R : ℝ) (H U V : Family D) (t : ℝ) :=
  1 / 2 * mean R H (fun p ↦ U p ^ 2) t - mean R H V t

def curvature (R : ℝ) (H U V : Family D) :=
  1 / 2 * second R H (fun p ↦ U p ^ 2) 0 - second R H V 0

theorem connected_smooth {R : ℝ} (hr : 0 < R) {H U V : Family D}
    (hH : ContDiff ℝ ∞ H) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (connected R H U V) :=
  (contDiff_const.mul (mean_smooth hH (hU.pow 2) hr)).sub (mean_smooth hH hV hr)

theorem connected_even {J : Fin D → Bool} {H U V : Family D} (hH : Reflects J H)
    (hU : Reflects J U) (hV : Reflects J V) (R t : ℝ) :
    connected R H U V (-t) = connected R H U V t := by
  have hu₂ : Reflects J (fun p ↦ U p ^ 2) := fun s x ↦ congrArg (· ^ 2) (hU s x)
  rw [connected, mean_even hH hu₂ R, mean_even hH hV R, connected]

theorem curvature_eq {R : ℝ} (hr : 0 < R) {H U V : Family D}
    (hH : ContDiff ℝ ∞ H) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    iteratedDeriv 2 (connected R H U V) 0 = curvature R H U V := by
  have h₂ : ContDiff ℝ ∞ (mean R H (fun p ↦ U p ^ 2)) := mean_smooth hH (hU.pow 2) hr
  have ha : ContDiff ℝ ∞ (fun t ↦ 1 / 2 * mean R H (fun p ↦ U p ^ 2) t) :=
    contDiff_const.mul h₂
  have hb := mean_smooth hH hV hr
  unfold connected curvature
  rw [iteratedDeriv_fun_sub (contDiff_infty.mp ha 2).contDiffAt
    (contDiff_infty.mp hb 2).contDiffAt, iteratedDeriv_const_mul_field,
    mean_second hH (hU.pow 2) hr, mean_second hH hV hr]

theorem curvature_bound {R : ℝ} (hr : 0 < R) {H U V : Family D}
    (hH : ContDiff ℝ ∞ H) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    {J : Fin D → Bool} (rH : Reflects J H) (rU : Reflects J U) (rV : Reflects J V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      |connected R H U V t - connected R H U V 0 -
        1 / 2 * curvature R H U V * t ^ 2| ≤ C * t ^ 4 := by
  rw [← curvature_eq hr hH hU hV]
  exact even_expansion (connected_smooth hr hH hU hV) (connected_even rH rU rV R)

theorem odd_mean {H U : Family D} (hH : ContDiff ℝ ∞ H) (hU : ContDiff ℝ ∞ U)
    (eH : ∀ t x, H (t, -x) = H (t, x)) (oU : ∀ t x, U (t, -x) = -U (t, x))
    (R t : ℝ) : mean R H U t = 0 :=
  boxProbExpect_even_odd_eq_zero R (smooth_slice hH t).continuous (smooth_slice hU t).continuous
    (eH t) (oU t)

end Connected

section Parity

variable {D : ℕ}

def truncatedFreeEnergy (R κ : ℝ) (H U V : Family D) (t : ℝ) :=
  -Real.log
    (boxIntegral R (fun p ↦ Real.exp (-(H p + U p / Real.sqrt κ + V p / κ))) t /
      boxIntegral R (fun p ↦ Real.exp (-H p)) t)

def threshold (M L : ℝ) := max 1 (4 * (M + L + 1) ^ 4 * Real.exp (M + L))

def tail (M L : ℝ) := 10 * (M + L + 1) ^ 4 * Real.exp (M + L)

theorem family_bound {F : Family D} (hf : ContDiff ℝ ∞ F) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |t| ≤ 1 → ∀ x : Point D,
      (∀ i, x i ∈ Set.Icc (-R) R) → |F (t, x)| ≤ M := by
  have hc := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (BoxMarginalFirstAndSecondVariation4D.isCompact_boxSet D (-R) R)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨|M|, abs_nonneg _, fun t ht x hx ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hM (t, x) ⟨abs_le.mp ht, fun i _ ↦ hx i⟩).trans (le_abs_self M)

theorem parity_integral {R : ℝ} (hr : 0 < R) {H U V : Family D}
    (hH : ContDiff ℝ ∞ H) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (eH : ∀ t x, H (t, -x) = H (t, x)) (oU : ∀ t x, U (t, -x) = -U (t, x))
    (eV : ∀ t x, V (t, -x) = V (t, x))
    {J : Fin D → Bool} (rH : Reflects J H) (rU : Reflects J U) (rV : Reflects J V) :
    ∃ C M L : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 ≤ L ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ κ : ℝ, threshold M L ≤ κ →
      |truncatedFreeEnergy R κ H U V t - truncatedFreeEnergy R κ H U V 0 -
        (-(1 / 2 * curvature R H U V * t ^ 2)) / κ| ≤
          C * t ^ 4 / κ + tail M L / κ ^ 2 := by
  obtain ⟨C, hc, hq⟩ := curvature_bound hr hH hU hV rH rU rV
  obtain ⟨M, hm, hu⟩ := family_bound hU R
  obtain ⟨L, hl, hv⟩ := family_bound hV R
  refine ⟨C, M, L, hc, hm, hl, fun t ht κ hκ ↦ ?_⟩
  have h₀ : |(0 : ℝ)| ≤ 1 := by norm_num
  exact boxParity_backgroundSubtracted_freeEnergy_twoLoop_le
    (F := t) (C_quart := C) (c₂_quad := curvature R H U V) hr hm hl hκ
    (smooth_slice hH t).continuous (smooth_slice hU t).continuous (smooth_slice hV t).continuous
    (eH t) (oU t) (eV t) (hu t ht) (hv t ht)
    (smooth_slice hH 0).continuous (smooth_slice hU 0).continuous (smooth_slice hV 0).continuous
    (eH 0) (oU 0) (eV 0) (hu 0 h₀) (hv 0 h₀) (hq t ht)

end Parity

/-! ## The SU(2) density in the same exponential coordinates -/

open Aperanton.ClayYangMillsDefs (su2IsCompactConnectedSimpleLieGroup)
open Aperanton.LieExpHaarJacobian4D (haarExpJacobian haarExpJacobian_pos
  log_haarExpJacobian_expansion)
open Aperanton.SimpleLieMatrixReduction4D
  (carrierHom carrierRange isClosed_carrierRange lieTangent frobNorm frobNorm_smul
    frobInner frobInner_self_eq_frobNorm_sq)

theorem fundamental_range :
    carrierRange su2IsCompactConnectedSimpleLieGroup = su2Subgroup := by
  apply SetLike.ext
  intro g
  constructor
  · rintro ⟨u, rfl⟩
    exact u.2
  · exact fun hg ↦ ⟨⟨g, hg⟩, rfl⟩

theorem log_density_bound :
    ∃ C > 0, ∀ X : Tangent, frobNorm X.1 ≤ 1 / 10 →
      |Real.log (haarExpJacobian X) + (4 / 24) * frobNorm X.1 ^ 2| ≤ C * frobNorm X.1 ^ 4 := by
  have h := log_haarExpJacobian_expansion su2IsCompactConnectedSimpleLieGroup
  rw [CompactSimpleGaugeData4D.killingRatio_su2_eq_kappaFund.1] at h
  let B (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :=
    ∀ hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin 2) ℂ)),
      ∃ C > 0, ∀ X : lieTangent G hG, frobNorm X.1 ≤ 1 / 10 →
        |Real.log (haarExpJacobian X) + (4 / 24) * frobNorm X.1 ^ 2| ≤ C * frobNorm X.1 ^ 4
  have hb : B (carrierRange su2IsCompactConnectedSimpleLieGroup) := fun _ ↦ h
  rw [fundamental_range] at hb
  exact hb isClosed_su2Subgroup

def lengthSq (u : ℂ) (v : ℝ) := Complex.normSq u + v ^ 2

theorem tangent_length (u : ℂ) (v : ℝ) :
    frobNorm (tangent u v).1 ^ 2 = 2 * lengthSq u v := by
  rw [← frobInner_self_eq_frobNorm_sq]
  change (Matrix.trace ((algebra u v)ᴴ * algebra u v)).re = _
  rw [algebra_skew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  have h : diagonal 0 = 1 := by
    rw [diagonal_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simpa only [h, mul_one, Real.cos_zero, mul_one, lengthSq] using diagonal_square u v 0

theorem haar_term :
    ∃ C > 0, ∀ (u : ℂ) (v t : ℝ), |t| * frobNorm (tangent u v).1 ≤ 1 / 10 →
      |-Real.log (haarExpJacobian (t • tangent u v)) - t ^ 2 * (lengthSq u v / 3)| ≤
        C * t ^ 4 * lengthSq u v ^ 2 := by
  obtain ⟨C, hc, he⟩ := log_density_bound
  refine ⟨4 * C, by positivity, fun u v t ht ↦ ?_⟩
  have hnorm : frobNorm (t • tangent u v : Tangent).1 = |t| * frobNorm (tangent u v).1 :=
    frobNorm_smul t _
  have hl := he (t • tangent u v) (hnorm.trans_le ht)
  rw [hnorm, mul_pow, sq_abs, tangent_length, show (4 : ℕ) = 2 * 2 from rfl,
    pow_mul, mul_pow, sq_abs, tangent_length] at hl
  rw [abs_le] at hl ⊢
  constructor <;> linarith only [hl.1, hl.2]


/-! ## Coordinates on the unfixed bonds

Use all three real tangent coordinates on every bond outside a specified
set. On the block tree the fixed bonds stay equal to one.
-/

section Coordinates

variable {N : Fin 4 → ℕ} [∀ j, NeZero (N j)] (S : Finset (Link4D N))

abbrev Free := {e : Link4D N // e ∉ S}
abbrev dim := Fintype.card (Free S × Fin 3)

def index : Free S × Fin 3 ≃ Fin (dim S) := Fintype.equivFin _

def flipIndex (i : Fin (dim S)) : Bool := decide (((index S).symm i).2 ≠ 0)

def coord (x : Point (dim S)) (e : Link4D N) (j : Fin 3) :=
  if h : e ∉ S then x (index S (⟨e, h⟩, j)) else 0

theorem coord_at (x : Point (dim S)) (e : Free S) (j : Fin 3) :
    coord S x e.1 j = x (index S (e, j)) := by
  rw [coord, dite_eq_left e.2]

theorem coord_neg (x : Point (dim S)) (e : Link4D N) (j : Fin 3) :
    coord S (-x) e j = -coord S x e j := by
  unfold coord
  split <;> simp

theorem coord_flip (x : Point (dim S)) (e : Link4D N) (j : Fin 3) :
    coord S (flip (flipIndex S) x) e j =
      if j = 0 then coord S x e j else -coord S x e j := by
  by_cases he : e ∉ S
  · simp [coord, he, flip, flipIndex, ite_not]
  · simp [coord, he]

def charge (x : Point (dim S)) (e : Link4D N) : ℂ :=
  (coord S x e 0 : ℂ) + coord S x e 1 * Complex.I

def cartan (x : Point (dim S)) (e : Link4D N) := coord S x e 2

theorem charge_neg (x : Point (dim S)) : charge S (-x) = -charge S x := by
  funext e
  simp only [charge, coord_neg, Complex.ofReal_neg, Pi.neg_apply]
  ring

theorem cartan_neg (x : Point (dim S)) : cartan S (-x) = -cartan S x :=
  funext fun e ↦ coord_neg S x e 2

theorem charge_flip (x : Point (dim S)) :
    charge S (flip (flipIndex S) x) = conj ∘ charge S x := by
  funext e
  simp [charge, coord_flip, Complex.conj_I]

theorem cartan_flip (x : Point (dim S)) :
    cartan S (flip (flipIndex S) x) = -cartan S x := by
  funext e
  simp [cartan, coord_flip]

theorem coord_smooth (e : Link4D N) (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : ℝ × Point (dim S) ↦ coord S p.2 e j) := by
  by_cases he : e ∉ S
  · simp only [coord, dite_eq_left he]
    exact (contDiff_apply ℝ (fun _ : Fin (dim S) ↦ ℝ) _).comp contDiff_snd
  · simp only [coord, dite_eq_right he]
    exact contDiff_const

theorem charge_smooth (e : Link4D N) :
    ContDiff ℝ ∞ (fun p : ℝ × Point (dim S) ↦ charge S p.2 e) :=
  (Complex.ofRealCLM.contDiff.comp (coord_smooth S e 0)).add
    ((Complex.ofRealCLM.contDiff.comp (coord_smooth S e 1)).mul contDiff_const)

theorem cartan_smooth (e : Link4D N) :
    ContDiff ℝ ∞ (fun p : ℝ × Point (dim S) ↦ cartan S p.2 e) := coord_smooth S e 2

def angle (a : Link4D N → ℝ) (t : ℝ) (e : Link4D N) :=
  if e ∈ S then 0 else t * a e

omit [∀ j, NeZero (N j)] in
theorem angle_neg (a : Link4D N → ℝ) (t : ℝ) : angle S a (-t) = -angle S a t := by
  funext e
  simp only [angle, Pi.neg_apply]
  split <;> simp

theorem angle_smooth (a : Link4D N → ℝ) (e : Link4D N) :
    ContDiff ℝ ∞ (fun p : ℝ × Point (dim S) ↦ angle S a p.1 e) := by
  unfold angle
  by_cases he : e ∈ S
  · simp only [ite_eq_left he]
    exact contDiff_const
  · simp only [ite_eq_right he]
    exact contDiff_fst.mul contDiff_const

def etaMode (N : Fin 4 → ℕ) (e : Link4D N) := linkAngle N 1 e

omit [∀ j, NeZero (N j)] in
theorem full_background (t : ℝ) :
    angle (∅ : Finset (Link4D N)) (etaMode N) t = linkAngle N t := by
  funext e
  simp only [angle, etaMode, linkAngle, Finset.notMem_empty, ↓reduceIte]
  split <;> ring

end Coordinates

section Wilson

variable {N : Fin 4 → ℕ} [∀ j, NeZero (N j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ)

def wilson (n : ℕ) : Family (dim S) := fun p ↦
  ∑ l : Plaquette4D N,
    diagonalVertex (angle S a p.1) (charge S p.2) (cartan S p.2) l n

theorem wilson_eq (n : ℕ) (t : ℝ) (x : Point (dim S)) :
    wilson S a n (t, x) = actionVertex (unit ∘ angle S a t)
      (leftCoordinates (angle S a t) (charge S x) (cartan S x)) n := by
  simp only [wilson, diagonalVertex_eq, actionVertex]

theorem wilson_smooth (n : ℕ) : ContDiff ℝ ∞ (wilson S a n) := by
  exact ContDiff.sum (s := Finset.univ) (f := fun l (p : ℝ × Point (dim S)) ↦
    diagonalVertex (angle S a p.1) (charge S p.2) (cartan S p.2) l n) fun l _ ↦
    smooth_diagonalVertex (E := ℝ × Point (dim S)) (θ := fun p ↦ angle S a p.1)
      (u := fun p ↦ charge S p.2) (v := fun p ↦ cartan S p.2)
      (angle_smooth S a) (charge_smooth S) (cartan_smooth S) l n

theorem wilson_reflects (n : ℕ) : Reflects (flipIndex S) (wilson S a n) := by
  intro t x
  simp only [wilson, angle_neg, charge_flip, cartan_flip, diagonalVertex_mirror]

theorem wilson_parity (n : ℕ) (t : ℝ) (x : Point (dim S)) :
    wilson S a n (t, -x) = (-1 : ℝ) ^ n * wilson S a n (t, x) := by
  have h : leftCoordinates (angle S a t) (charge S (-x)) (cartan S (-x)) =
      (-1 : ℝ) • leftCoordinates (angle S a t) (charge S x) (cartan S x) := by
    rw [neg_one_smul, charge_neg, cartan_neg]
    funext e
    simp only [leftCoordinates, Pi.neg_apply, algebra_neg, twist, mul_neg]
  rw [wilson_eq, wilson_eq, h, actionVertex_scale]

def jac (S : Finset (Link4D N)) : Family (dim S) :=
  fun p ↦ ∑ e : Link4D N, lengthSq (charge S p.2 e) (cartan S p.2 e) / 3

theorem jac_smooth : ContDiff ℝ ∞ (jac S) := by
  unfold jac
  refine ContDiff.sum fun e _ ↦ ?_
  have hr := Complex.reCLM.contDiff.comp (charge_smooth S e)
  have hi := Complex.imCLM.contDiff.comp (charge_smooth S e)
  simp only [lengthSq, Complex.normSq_apply]
  exact (((hr.mul hr).add (hi.mul hi)).add ((cartan_smooth S e).pow 2)).div_const _

theorem jac_reflects : Reflects (flipIndex S) (jac S) := by
  intro t x
  simp [jac, charge_flip, cartan_flip, lengthSq, Complex.normSq_apply]

theorem jac_even (t : ℝ) (x : Point (dim S)) : jac S (t, -x) = jac S (t, x) := by
  simp [jac, charge_neg, cartan_neg, lengthSq, Complex.normSq_apply]

def quartic : Family (dim S) := wilson S a 4 + jac S

theorem quartic_smooth : ContDiff ℝ ∞ (quartic S a) :=
  (wilson_smooth S a 4).add (jac_smooth S)

theorem quartic_reflects : Reflects (flipIndex S) (quartic S a) := by
  intro t x
  exact congrArg₂ (· + ·) (wilson_reflects S a 4 t x) (jac_reflects S t x)

theorem quadratic_even (t : ℝ) (x : Point (dim S)) :
    wilson S a 2 (t, -x) = wilson S a 2 (t, x) := by
  simpa only [even_two.neg_one_pow, one_mul] using wilson_parity S a 2 t x

theorem cubic_odd (t : ℝ) (x : Point (dim S)) :
    wilson S a 3 (t, -x) = -wilson S a 3 (t, x) := by
  simpa only [(by decide : Odd 3).neg_one_pow, neg_one_mul] using wilson_parity S a 3 t x

theorem quartic_even (t : ℝ) (x : Point (dim S)) :
    quartic S a (t, -x) = quartic S a (t, x) := by
  have he := wilson_parity S a 4 t x
  rw [(by decide : Even 4).neg_one_pow, one_mul] at he
  exact congrArg₂ (· + ·) he (jac_even S t x)

theorem cubic_mean (R t : ℝ) :
    mean R (wilson S a 2) (wilson S a 3) t = 0 :=
  odd_mean (wilson_smooth S a 2) (wilson_smooth S a 3)
    (quadratic_even S a) (cubic_odd S a) R t

def wilsonCurvature (R : ℝ) := curvature R (wilson S a 2) (wilson S a 3) (quartic S a)

theorem wilson_curvature_bound {R : ℝ} (hr : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      |connected R (wilson S a 2) (wilson S a 3) (quartic S a) t -
        connected R (wilson S a 2) (wilson S a 3) (quartic S a) 0 -
        1 / 2 * wilsonCurvature S a R * t ^ 2| ≤ C * t ^ 4 :=
  curvature_bound hr (wilson_smooth S a 2) (wilson_smooth S a 3) (quartic_smooth S a)
    (wilson_reflects S a 2) (wilson_reflects S a 3) (quartic_reflects S a)

theorem wilson_truncated {R : ℝ} (hr : 0 < R) :
    ∃ C M L : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 ≤ L ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ κ : ℝ, threshold M L ≤ κ →
      |truncatedFreeEnergy R κ (wilson S a 2) (wilson S a 3) (quartic S a) t -
        truncatedFreeEnergy R κ (wilson S a 2) (wilson S a 3) (quartic S a) 0 -
        (-(1 / 2 * wilsonCurvature S a R * t ^ 2)) / κ| ≤
          C * t ^ 4 / κ + tail M L / κ ^ 2 :=
  parity_integral hr (wilson_smooth S a 2) (wilson_smooth S a 3) (quartic_smooth S a)
    (quadratic_even S a) (cubic_odd S a) (quartic_even S a)
    (wilson_reflects S a 2) (wilson_reflects S a 3) (quartic_reflects S a)

end Wilson

/-! ## Matching the exponential curves to the lattice weight -/

open Aperanton.MonopoleFreeOpenCylinder4D (su2DiagRot su2DiagRot_zero)
open Aperanton.SimpleLieMatrixReduction4D (unitary_conjTranspose_mul_self)

theorem relocate (a : ℝ) (u : ℂ) (v τ : ℝ) :
    NormedSpace.exp (τ • algebra u v) * (unit a).1 =
      (unit a).1 * NormedSpace.exp (τ • algebra (twist (-a) u) v) := by
  have he := exp_conj_unitary_ecwh (unit a) (τ • algebra (twist (-a) u) v)
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, to_left, sub_self, twist_zero] at he
  rw [he, Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.mul_one]

section Lattice

variable {N : Fin 4 → ℕ}

def perturbed (θ : Link4D N → ℝ) (u : Link4D N → ℂ) (v : Link4D N → ℝ) (τ : ℝ)
    (e : Link4D N) := motion (tangent (u e) (v e)) τ * su2DiagRot (θ e)

theorem perturbed_eq (θ : Link4D N → ℝ) (u : Link4D N → ℂ) (v : Link4D N → ℝ)
    (τ : ℝ) (e : Link4D N) :
    (perturbed θ u v τ e).1 =
      rightExpLinkField (unit ∘ θ) (leftCoordinates θ u v) (left_skew θ u v) τ e :=
  Subtype.ext (relocate (θ e) (u e) (v e) τ)

theorem deficit_eq (θ : Link4D N → ℝ) (u : Link4D N → ℂ) (v : Link4D N → ℝ)
    (p : Plaquette4D N) (τ : ℝ) :
    2 - su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (perturbed θ u v τ) p) =
      wilsonPlaqDeficitCurve (unit ∘ θ) (leftCoordinates θ u v) (left_skew θ u v) p τ := by
  have e : (plaquetteHolonomy4D (perturbed θ u v τ) p).1 =
      plaquetteHolonomy4D (fun i ↦ (perturbed θ u v τ i).1) p := rfl
  simp_rw [perturbed_eq] at e
  change 2 - (Matrix.trace (plaquetteHolonomy4D (perturbed θ u v τ) p).1.1).re = _
  rw [e, wilsonPlaqDeficitCurve, Nat.cast_ofNat]

variable [∀ j, NeZero (N j)]

def field (S : Finset (Link4D N)) (a : Link4D N → ℝ)
    (t : ℝ) (x : Point (dim S)) (τ : ℝ) :=
  perturbed (angle S a t) (charge S x) (cartan S x) τ

def action (S : Finset (Link4D N)) (a : Link4D N → ℝ)
    (t : ℝ) (x : Point (dim S)) (τ : ℝ) :=
  ∑ p : Plaquette4D N, (2 - su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (field S a t x τ) p))

theorem action_boltzmann (S : Finset (Link4D N)) (a : Link4D N → ℝ)
    (t : ℝ) (x : Point (dim S)) (τ κ : ℝ) :
    wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq κ (field S a t x τ) =
      Real.exp (2 * κ * Fintype.card (Plaquette4D N)) * Real.exp (-κ * action S a t x τ) := by
  rw [wilsonBoltzmann4D, wilsonAction4D, ← Real.exp_add]
  congr 1
  simp only [action, Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul]
  ring

end Lattice

theorem word_smooth {d : ℕ} (A X B : Four d) (P : Square d) (k : Counts) :
    ContDiff ℝ ∞ (word A X B P k) := by
  have h (j : ℕ) (n : ℕ) : ContDiff ℝ j (wordDeriv A X B P n k) := by
    induction j generalizing n with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
        (next_word A X B P n k t).continuousAt)
    | succ j ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (next_word A X B P n k t).differentiableAt, by simp, ?_⟩
      rw [show deriv (wordDeriv A X B P n k) = wordDeriv A X B P (n + 1) k from
        funext fun t ↦ (next_word A X B P n k t).deriv]
      exact ih _
  exact contDiff_infty.mpr fun j ↦ h j 0

theorem deficit_smooth {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Square d) (hX : ∀ e, (X e)ᴴ = -X e) (p : Plaquette4D N) :
    ContDiff ℝ ∞ (wilsonPlaqDeficitCurve U X hX p) := by
  rw [deficit_as_word]
  exact contDiff_const.sub (word_smooth _ _ _ _ _)

section FullAction

variable {N : Fin 4 → ℕ} [∀ j, NeZero (N j)] (S : Finset (Link4D N))
    (a : Link4D N → ℝ) (t : ℝ) (x : Point (dim S))

theorem action_expansion :
    action S a t x = fun τ ↦ ∑ p : Plaquette4D N, wilsonPlaqDeficitCurve
      (unit ∘ angle S a t) (leftCoordinates (angle S a t) (charge S x) (cartan S x))
      (left_skew _ _ _) p τ := by
  funext τ
  exact Finset.sum_congr rfl fun p _ ↦ deficit_eq _ _ _ p τ

theorem action_smooth : ContDiff ℝ ∞ (action S a t x) := by
  rw [action_expansion]
  exact ContDiff.sum fun p _ ↦ deficit_smooth _ _ _ p

theorem action_coeff {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (action S a t x) 0 / n.factorial = wilson S a n (t, x) := by
  let U := unit ∘ angle S a t
  let X := leftCoordinates (angle S a t) (charge S x) (cartan S x)
  have hX : ∀ e, (X e)ᴴ = -X e := left_skew _ _ _
  have hp (p : Plaquette4D N) (_ : p ∈ Finset.univ) :
      ContDiffAt ℝ n (wilsonPlaqDeficitCurve U X hX p) 0 :=
    (contDiff_infty.mp (deficit_smooth U X hX p) n).contDiffAt
  rw [action_expansion, iteratedDeriv_fun_sum hp, Finset.sum_div, wilson_eq]
  exact Finset.sum_congr rfl fun p _ ↦ plaqVertex_eq U X hX p hn

end FullAction

/-! ## Smoothness of the normalized blocking kernel

The integrand of each link normalizer is the exponential of a continuous
function of one SU(2) variable. Its argument depends linearly on a matrix
sum. Work in the Banach algebra of continuous functions to differentiate
the normalization at every matrix, including the zero sum.
-/

open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalAngularCancellationForWilsonInsertions4D (chi_cont compact_int)
open Aperanton.SU2StapledNormalizer4D (chi)

theorem smooth_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    ContDiff ℝ ∞ (NormedSpace.exp : A → A) := by
  have h : AnalyticOnNhd ℝ (NormedSpace.exp : A → A) Set.univ :=
    fun x _ ↦ NormedSpace.exp_analytic x
  exact h.contDiff

abbrev Test := C(SU2Group, ℝ)

def haarLinear : Test →ₗ[ℝ] ℝ where
  toFun f := ∫ v, f v ∂probHaar SU2Group
  map_add' f g := integral_add (compact_int f.continuous) (compact_int g.continuous)
  map_smul' r f := integral_const_mul r f

def haarFunctional : Test →L[ℝ] ℝ :=
  haarLinear.mkContinuous 1 fun f ↦ by
    change ‖∫ v, f v ∂probHaar SU2Group‖ ≤ _
    rw [one_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h : (∫ v, ‖f v‖ ∂probHaar SU2Group) ≤ ∫ _v, ‖f‖ ∂probHaar SU2Group :=
      integral_mono (compact_int f.continuous.norm) (integrable_const _)
        (fun v ↦ f.norm_coe_le_norm v)
    simpa using h

def linearTest : Square 2 →ₗ[ℝ] Test where
  toFun A := ⟨fun v ↦ (Matrix.trace (A * v.1.1)).re,
    Complex.continuous_re.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_subtype_val)).matrix_trace⟩
  map_add' A B := by
    ext v
    exact (readTrace v.1.1).map_add A B
  map_smul' r A := by
    ext v
    exact (readTrace v.1.1).map_smul r A

def partition (A : Square 2) :=
  haarFunctional (NormedSpace.exp (linearTest A))

theorem partition_integral (A : Square 2) :
    partition A = ∫ v : SU2Group, Real.exp (Matrix.trace (A * v.1.1)).re ∂probHaar SU2Group := by
  change (∫ v, (NormedSpace.exp (linearTest A)) v ∂probHaar SU2Group) = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ v)
    (continuous_eval_const v) (linearTest A)

theorem partition_smooth : ContDiff ℝ ∞ partition :=
  haarFunctional.contDiff.comp (smooth_exp.comp linearTest.toContinuousLinearMap.contDiff)

theorem partition_pos (A : Square 2) : 0 < partition A := by
  rw [partition_integral]
  exact integral_exp_pos (compact_int (Real.continuous_exp.comp (linearTest A).continuous))

def dagger : Square 2 →ₗ[ℝ] Square 2 where
  toFun M := Mᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' r M := by simp [Matrix.conjTranspose_smul]

section GroupCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nf Nc : Fin 4 → ℕ}

def SmoothGroup (u : E → SU2Group) := ContDiff ℝ ∞ (fun p ↦ (u p).1.1)

theorem SmoothGroup.mul {u v : E → SU2Group} (hu : SmoothGroup u) (hv : SmoothGroup v) :
    SmoothGroup (fun p ↦ u p * v p) :=
  ContDiff.mul hu hv

theorem SmoothGroup.inv {u : E → SU2Group} (hu : SmoothGroup u) :
    SmoothGroup (fun p ↦ (u p)⁻¹) :=
  dagger.toContinuousLinearMap.contDiff.comp hu

theorem SmoothGroup.chi_apply {u : E → SU2Group} (hu : SmoothGroup u) :
    ContDiff ℝ ∞ (fun p ↦ chi (u p)) :=
  smooth_trace (W := fun p ↦ (u p).1.1) hu

theorem smooth_fwd {U : E → Link4D Nf → SU2Group} (h : ∀ e, SmoothGroup (fun p ↦ U p e))
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    SmoothGroup (fun p ↦ fwdTransPath (U p) z η σ) := by
  have hs (y : Site4D Nf) (i : Fin 4) (b : Bool) :
      SmoothGroup (fun p ↦ condStepHol (U p) y i b) := by
    cases b
    · exact contDiff_const
    · exact h (y, i)
  unfold fwdTransPath
  exact (((hs _ _ _).mul (hs _ _ _)).mul (hs _ _ _)).mul (hs _ _ _)

theorem smooth_path {U : E → Link4D Nf → SU2Group} (h : ∀ e, SmoothGroup (fun p ↦ U p e))
    (l : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    SmoothGroup (fun p ↦ stapledPathHolonomy (U p) l η σ) :=
  ((smooth_fwd h _ η σ).mul ((h _).mul (h _))).mul (smooth_fwd h _ η σ).inv

def sourceMatrix (c : ℝ) (U : Link4D Nf → SU2Group) (l : Link4D Nc) :=
  (c / 192 : ℝ) • ∑ η ∈ faceOffsets4D l.2, ∑ σ : Equiv.Perm (Fin 4),
    ((stapledPathHolonomy U l η σ)⁻¹).1.1

theorem source_act (c : ℝ) (U : Link4D Nf → SU2Group) (l : Link4D Nc) (v : SU2Group) :
    stapledLinkAct chi c U l v = (Matrix.trace (sourceMatrix c U l * v.1.1)).re := by
  rw [stapledLinkAct_def]
  change _ = readTrace v.1.1 (sourceMatrix c U l)
  simp only [sourceMatrix, map_smul, map_sum, smul_eq_mul]
  rfl

theorem source_partition (c : ℝ) (U : Link4D Nf → SU2Group) (l : Link4D Nc) :
    stapledLinkNorm SU2Group chi c U l = partition (sourceMatrix c U l) := by
  simp only [stapledLinkNorm, source_act, partition_integral]

theorem source_smooth {U : E → Link4D Nf → SU2Group} (h : ∀ e, SmoothGroup (fun p ↦ U p e))
    {c : E → ℝ} (hc : ContDiff ℝ ∞ c) (l : Link4D Nc) :
    ContDiff ℝ ∞ (fun p ↦ sourceMatrix (c p) (U p) l) := by
  unfold sourceMatrix
  refine (hc.div_const _).smul (ContDiff.sum fun η _ ↦ ContDiff.sum fun σ _ ↦ ?_)
  exact (smooth_path h l η σ).inv

theorem kernel_smooth {U : E → Link4D Nf → SU2Group} (h : ∀ e, SmoothGroup (fun p ↦ U p e))
    {c : E → ℝ} (hc : ContDiff ℝ ∞ c) (l : Link4D Nc)
    {v : E → SU2Group} (hv : SmoothGroup v) :
    ContDiff ℝ ∞ (fun p ↦ stapledLinkKer SU2Group chi (c p) (U p) l (v p)) := by
  simp only [stapledLinkKer, source_partition, source_act]
  have hM := source_smooth h hc l
  exact (smooth_trace (W := fun p ↦ sourceMatrix (c p) (U p) l * (v p).1.1)
    (hM.mul hv)).exp.div (partition_smooth.comp hM) fun _ ↦ (partition_pos _).ne'

theorem block_smooth [∀ j, NeZero (Nc j)]
    {U : E → Link4D Nf → SU2Group} (h : ∀ e, SmoothGroup (fun p ↦ U p e))
    {c : E → ℝ} (hc : ContDiff ℝ ∞ c)
    {V : E → Link4D Nc → SU2Group} (hv : ∀ l, SmoothGroup (fun p ↦ V p l)) :
    ContDiff ℝ ∞ (fun p ↦ stapledBlockKer SU2Group chi (c p) (U p) (V p)) := by
  unfold stapledBlockKer
  exact contDiff_prod (t := Finset.univ) (f := fun l p ↦
    stapledLinkKer SU2Group chi (c p) (U p) l (V p l)) fun l _ ↦ kernel_smooth h hc l (hv l)

end GroupCalculus

/-! ## The actual block with a diagonal coarse field -/

section Profiles

variable {N Nc : Fin 4 → ℕ}

def target (b : Link4D Nc → ℝ) (t : ℝ) (e : Link4D Nc) := su2DiagRot (t * b e)

theorem motion_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → ℝ} {u : E → ℂ} {v : E → ℝ}
    (ht : ContDiff ℝ ∞ t) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    SmoothGroup (fun p ↦ motion (tangent (u p) (v p)) (t p)) :=
  smooth_exp.comp (ht.smul (smooth_algebra hu hv))

variable [∀ j, NeZero (N j)] (S : Finset (Link4D N)) (a : Link4D N → ℝ)

abbrev Profile (D : ℕ) := ℝ × (ℝ × Point D)

def sample (p : Profile (dim S)) := field S a p.2.1 p.2.2 p.1

theorem sample_smooth (e : Link4D N) :
    SmoothGroup (fun p ↦ sample S a p e) := by
  have hc : SmoothGroup (fun p : Profile (dim S) ↦
      motion (tangent (charge S p.2.2 e) (cartan S p.2.2 e)) p.1) :=
    motion_smooth contDiff_fst ((charge_smooth S e).comp contDiff_snd)
      ((cartan_smooth S e).comp contDiff_snd)
  have hd : SmoothGroup (fun p : Profile (dim S) ↦ su2DiagRot (angle S a p.2.1 e)) :=
    smooth_diagonal ((angle_smooth S a e).comp contDiff_snd)
  exact hc.mul hd

theorem sample_action_smooth :
    ContDiff ℝ ∞ (fun p : Profile (dim S) ↦ action S a p.2.1 p.2.2 p.1) := by
  have h (l : Plaquette4D N) :
      SmoothGroup (fun p ↦ plaquetteHolonomy4D (sample S a p) l) := by
    unfold plaquetteHolonomy4D
    exact (((sample_smooth S a _).mul (sample_smooth S a _)).mul
      (sample_smooth S a _).inv).mul (sample_smooth S a _).inv
  unfold action
  exact ContDiff.sum fun l _ ↦ contDiff_const.sub (h l).chi_apply

theorem motion_reverse (u : ℂ) (v τ : ℝ) :
    motion (tangent (-u) (-v)) τ = motion (tangent u v) (-τ) := by
  have he : tangent (-u) (-v) = -tangent u v := Subtype.ext (algebra_neg _ _).symm
  rw [he, motion, motion, smul_neg, neg_smul]

theorem field_reverse (t : ℝ) (x : Point (dim S)) (τ : ℝ) :
    field S a t (-x) τ = field S a t x (-τ) := by
  funext e
  simp only [field, perturbed, charge_neg, cartan_neg, Pi.neg_apply, motion_reverse]

variable [∀ j, NeZero (Nc j)] (b : Link4D Nc → ℝ) (c : ℝ)

def kernelEnergy : Profile (dim S) → ℝ := fun p ↦
  -Real.log (stapledBlockKer SU2Group chi c (sample S a p) (target b p.2.1))

theorem kernelEnergy_smooth : ContDiff ℝ ∞ (kernelEnergy S a b c) := by
  have hv (e : Link4D Nc) :
      SmoothGroup (fun p : Profile (dim S) ↦ target b p.2.1 e) :=
    smooth_diagonal ((contDiff_fst.comp contDiff_snd).mul contDiff_const)
  exact ((block_smooth (sample_smooth S a) (c := fun _ ↦ c) contDiff_const hv).log
    (fun p ↦ (stapledBlockKer_pos SU2Group chi_cont c _ _).ne')).neg

theorem kernelEnergy_reverse (t : ℝ) (x : Point (dim S)) (τ : ℝ) :
    kernelEnergy S a b c (τ, t, -x) = kernelEnergy S a b c (-τ, t, x) := by
  simp only [kernelEnergy, sample, field_reverse]

end Profiles

open Aperanton.ClayYangMillsDefs (su2J su2OfPair_val)

theorem Weyl_algebra (u : ℂ) (v : ℝ) :
    su2J.1.1 * algebra u v * (su2J.1.1)ᴴ = algebra (conj u) (-v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2J, su2OfPair_val, algebra, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, ← starRingEnd_apply]

theorem Weyl_diagonal (t : ℝ) : su2J * su2DiagRot t * su2J⁻¹ = su2DiagRot (-t) := by
  apply Subtype.ext
  apply Subtype.ext
  change su2J.1.1 * diagonal t * (su2J.1.1)ᴴ = diagonal (-t)
  rw [diagonal_entries, diagonal_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2J, su2OfPair_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem Weyl_motion (u : ℂ) (v τ : ℝ) : su2J * motion (tangent u v) τ * su2J⁻¹ =
    motion (tangent (conj u) (-v)) τ := by
  apply Subtype.ext
  apply Subtype.ext
  change su2J.1.1 * NormedSpace.exp (τ • algebra u v) * (su2J.1.1)ᴴ =
    NormedSpace.exp (τ • algebra (conj u) (-v))
  rw [← exp_conj_unitary_ecwh, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Weyl_algebra]

section Reflection

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ)

theorem field_mirror (t : ℝ) (x : Point (dim S)) (τ : ℝ) :
    field S a (-t) (flip (flipIndex S) x) τ =
      gaugeTransform4D (fun _ ↦ su2J) (field S a t x τ) := by
  funext e
  simp only [field, perturbed, charge_flip, cartan_flip, angle_neg,
    Function.comp_apply, Pi.neg_apply, gaugeTransform4D]
  rw [← Weyl_diagonal, ← Weyl_motion]
  group

variable [∀ j, NeZero (Nc j)] (b : Link4D Nc → ℝ) (c : ℝ)

theorem kernelEnergy_mirror (hN : ∀ i, N i = 2 * Nc i)
    (t : ℝ) (x : Point (dim S)) (τ : ℝ) :
    kernelEnergy S a b c (τ, -t, flip (flipIndex S) x) = kernelEnergy S a b c (τ, t, x) := by
  have hv : target b (-t) =
      gaugeTransform4D (coarseGaugeOf (fun _ : Site4D N ↦ su2J)) (target b t) := by
    funext l
    simp only [target, neg_mul, gaugeTransform4D, coarseGaugeOf, Weyl_diagonal]
  simp only [kernelEnergy, sample, field_mirror, hv]
  rw [stapledBlockKer_gauge_covariant SU2Group hN chi_cont
    (charPlaq_conj SU2Group su2FundRep)]

end Reflection

/-! ## Coefficients induced by blocking -/

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def partialD (f : ℝ × E → ℝ) (n : ℕ) (p : ℝ × E) :=
  iteratedDeriv n (fun τ ↦ f (τ, p.2)) p.1

theorem partialD_smooth {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (partialD f n) := by
  induction n generalizing f with
  | zero =>
    rw [show partialD f 0 = f by funext p; simp only [partialD, iteratedDeriv_zero]]
    exact hf
  | succ n ih =>
    have he : partialD f (n + 1) = partialD (rate f) n := by
      funext p
      have h : deriv (fun τ ↦ f (τ, p.2)) = fun τ ↦ rate f (τ, p.2) :=
        funext fun t ↦ (rate_deriv hf t p.2).deriv
      rw [partialD, iteratedDeriv_succ', h]
      rfl
    rw [he]
    exact ih (rate_smooth hf)

def coefficient (f : ℝ × E → ℝ) (n : ℕ) (x : E) :=
  iteratedDeriv n (fun τ ↦ f (τ, x)) 0 / n.factorial

theorem coefficient_smooth {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (coefficient f n) :=
  ((partialD_smooth hf n).comp (contDiff_const.prodMk contDiff_id)).div_const _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem coefficient_neg {f : ℝ × E → ℝ} {x y : E} (h : ∀ τ, f (τ, y) = f (-τ, x))
    (n : ℕ) : coefficient f n y = (-1 : ℝ) ^ n * coefficient f n x := by
  rw [coefficient, coefficient, show (fun τ ↦ f (τ, y)) = fun τ ↦ f (-τ, x) from funext h,
    iteratedDeriv_comp_neg n (fun τ ↦ f (τ, x)), neg_zero, smul_eq_mul, mul_div_assoc]

end Coefficients

section BlockVertices

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ) (c : ℝ)

def induced (n : ℕ) := coefficient (kernelEnergy S a b c) n

theorem induced_smooth (n : ℕ) : ContDiff ℝ ∞ (induced S a b c n) :=
  coefficient_smooth (kernelEnergy_smooth S a b c) n

theorem induced_parity (n : ℕ) (t : ℝ) (x : Point (dim S)) :
    induced S a b c n (t, -x) = (-1 : ℝ) ^ n * induced S a b c n (t, x) :=
  coefficient_neg (f := kernelEnergy S a b c) (kernelEnergy_reverse S a b c t x) n

theorem induced_reflects (hN : ∀ i, N i = 2 * Nc i) (n : ℕ) :
    Reflects (flipIndex S) (induced S a b c n) := by
  intro t x
  simp only [induced, coefficient, kernelEnergy_mirror S a b c hN]

def oddVertex := wilson S a 3 + induced S a b c 1
def evenVertex := quartic S a + induced S a b c 2

theorem odd_smooth : ContDiff ℝ ∞ (oddVertex S a b c) :=
  (wilson_smooth S a 3).add (induced_smooth S a b c 1)

theorem even_smooth : ContDiff ℝ ∞ (evenVertex S a b c) :=
  (quartic_smooth S a).add (induced_smooth S a b c 2)

theorem odd_reflects (hN : ∀ i, N i = 2 * Nc i) :
    Reflects (flipIndex S) (oddVertex S a b c) :=
  fun t x ↦ congrArg₂ (· + ·) (wilson_reflects S a 3 t x) (induced_reflects S a b c hN 1 t x)

theorem even_reflects (hN : ∀ i, N i = 2 * Nc i) :
    Reflects (flipIndex S) (evenVertex S a b c) :=
  fun t x ↦ congrArg₂ (· + ·) (quartic_reflects S a t x) (induced_reflects S a b c hN 2 t x)

theorem odd_reverse (t : ℝ) (x : Point (dim S)) :
    oddVertex S a b c (t, -x) = -oddVertex S a b c (t, x) := by
  simp only [oddVertex, Pi.add_apply, cubic_odd, induced_parity, pow_one, neg_one_mul]
  ring

theorem even_reverse (t : ℝ) (x : Point (dim S)) :
    evenVertex S a b c (t, -x) = evenVertex S a b c (t, x) := by
  simp only [evenVertex, Pi.add_apply, quartic_even, induced_parity, even_two.neg_one_pow, one_mul]

theorem odd_zero (R t : ℝ) :
    mean R (wilson S a 2) (oddVertex S a b c) t = 0 :=
  odd_mean (wilson_smooth S a 2) (odd_smooth S a b c) (quadratic_even S a)
    (odd_reverse S a b c) R t

def blockCurvature (R : ℝ) :=
  curvature R (wilson S a 2) (oddVertex S a b c) (evenVertex S a b c)

def blockCoefficient (R : ℝ) :=
  connected R (wilson S a 2) (oddVertex S a b c) (evenVertex S a b c)

theorem block_curvature_eq {R : ℝ} (hr : 0 < R) :
    iteratedDeriv 2 (blockCoefficient S a b c R) 0 = blockCurvature S a b c R :=
  curvature_eq hr (wilson_smooth S a 2) (odd_smooth S a b c) (even_smooth S a b c)

theorem block_curvature_bound (hN : ∀ i, N i = 2 * Nc i) {R : ℝ} (hr : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      |blockCoefficient S a b c R t - blockCoefficient S a b c R 0 -
        1 / 2 * blockCurvature S a b c R * t ^ 2| ≤ C * t ^ 4 :=
  curvature_bound hr (wilson_smooth S a 2) (odd_smooth S a b c) (even_smooth S a b c)
    (wilson_reflects S a 2) (odd_reflects S a b c hN) (even_reflects S a b c hN)

theorem block_truncated (hN : ∀ i, N i = 2 * Nc i) {R : ℝ} (hr : 0 < R) :
    ∃ C M L : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 ≤ L ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ κ : ℝ, threshold M L ≤ κ →
      |truncatedFreeEnergy R κ (wilson S a 2) (oddVertex S a b c) (evenVertex S a b c) t -
        truncatedFreeEnergy R κ (wilson S a 2) (oddVertex S a b c) (evenVertex S a b c) 0 -
        (-(1 / 2 * blockCurvature S a b c R * t ^ 2)) / κ| ≤
          C * t ^ 4 / κ + tail M L / κ ^ 2 :=
  parity_integral hr (wilson_smooth S a 2) (odd_smooth S a b c) (even_smooth S a b c)
    (quadratic_even S a) (odd_reverse S a b c) (even_reverse S a b c)
    (wilson_reflects S a 2) (odd_reflects S a b c hN) (even_reflects S a b c hN)

end BlockVertices

/-! ## Separating the mixed Wilson and kernel contraction -/

open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D (boxProbExpect_add)

section Contractions

variable {D : ℕ} {H U V A B : Family D}

theorem mean_add (hH : ContDiff ℝ ∞ H) (hU : ContDiff ℝ ∞ U)
    (hV : ContDiff ℝ ∞ V) (R t : ℝ) :
    mean R H (U + V) t = mean R H U t + mean R H V t :=
  boxProbExpect_add (smooth_slice hH t).continuous (smooth_slice hU t).continuous
    (smooth_slice hV t).continuous

theorem connected_add (hH : ContDiff ℝ ∞ H) (hU : ContDiff ℝ ∞ U)
    (hV : ContDiff ℝ ∞ V) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (R t : ℝ) :
    connected R H (U + A) (V + B) t = connected R H U V t +
      mean R H (U * A) t + connected R H A B t := by
  have he : (fun p ↦ (U + A) p ^ 2) =
      ((fun p ↦ U p ^ 2) + (U * A + U * A)) + (fun p ↦ A p ^ 2) := by
    funext p
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  have h : ContDiff ℝ ∞ (U * A) := hU.mul hA
  have hh : ContDiff ℝ ∞ (U * A + U * A) := h.add h
  have hp : ContDiff ℝ ∞ ((fun p ↦ U p ^ 2) + (U * A + U * A)) := (hU.pow 2).add hh
  unfold connected
  rw [he, mean_add hH hp (hA.pow 2),
    mean_add hH (hU.pow 2) hh, mean_add hH h h, mean_add hH hV hB]
  ring

theorem curvature_add {R : ℝ} (hr : 0 < R) (hH : ContDiff ℝ ∞ H) (hU : ContDiff ℝ ∞ U)
    (hV : ContDiff ℝ ∞ V) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    curvature R H (U + A) (V + B) = curvature R H U V +
      second R H (U * A) 0 + curvature R H A B := by
  have he := funext (connected_add hH hU hV hA hB R)
  have h₁ := connected_smooth hr hH hU hV
  have h : ContDiff ℝ ∞ (U * A) := hU.mul hA
  have h₂ := mean_smooth hH h hr
  have h₃ := connected_smooth hr hH hA hB
  rw [← curvature_eq (U := U + A) (V := V + B) hr hH (hU.add hA) (hV.add hB), he,
    iteratedDeriv_fun_add (contDiff_infty.mp (h₁.add h₂) 2).contDiffAt
      (contDiff_infty.mp h₃ 2).contDiffAt,
    iteratedDeriv_fun_add (contDiff_infty.mp h₁ 2).contDiffAt
      (contDiff_infty.mp h₂ 2).contDiffAt,
    curvature_eq hr hH hU hV, mean_second hH h hr, curvature_eq hr hH hA hB]

end Contractions

section KernelResponse

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ) (c : ℝ)

theorem block_curvature_split {R : ℝ} (hr : 0 < R) :
    blockCurvature S a b c R = wilsonCurvature S a R +
      second R (wilson S a 2) (wilson S a 3 * induced S a b c 1) 0 +
      curvature R (wilson S a 2) (induced S a b c 1) (induced S a b c 2) :=
  curvature_add hr (wilson_smooth S a 2) (wilson_smooth S a 3) (quartic_smooth S a)
    (induced_smooth S a b c 1) (induced_smooth S a b c 2)

theorem kernelEnergy_zero : kernelEnergy S a b 0 = 0 := by
  funext p
  simp [kernelEnergy, stapledBlockKer, stapledLinkKer, stapledLinkNorm, stapledLinkAct]

theorem induced_zero (n : ℕ) : induced S a b 0 n = 0 := by
  funext p
  simp [induced, coefficient, kernelEnergy_zero]

theorem block_curvature_zero (R : ℝ) : blockCurvature S a b 0 R = wilsonCurvature S a R := by
  simp only [blockCurvature, oddVertex, evenVertex, induced_zero, add_zero, wilsonCurvature]

end KernelResponse

/-! ## The non-tree variables of the block integral -/

open Aperanton.HotOrbitAndSoftBlock4D (coarseBoltzmann4D)
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D (coarseBlockBg)
open Aperanton.LieExpHaarJacobian4D (expLie_zero)

theorem tangent_zero : tangent 0 0 = 0 := by
  apply Subtype.ext
  change algebra 0 0 = 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [algebra]

theorem motion_origin (X : Tangent) : motion X 0 = 1 := by
  rw [motion, zero_smul, expLie_zero]

theorem motion_fixed (τ : ℝ) : motion (tangent 0 0) τ = 1 := by
  rw [motion, tangent_zero, smul_zero, expLie_zero]

section Axial

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]

omit [∀ j, NeZero (Nc j)] in
theorem field_fixed (S : Finset (Link4D N)) (a : Link4D N → ℝ)
    (t : ℝ) (x : Point (dim S)) (τ : ℝ) {e : Link4D N} (he : e ∈ S) :
    field S a t x τ e = 1 := by
  simp [field, perturbed, charge, cartan, coord, angle, he, motion_fixed, su2DiagRot_zero]

abbrev tree (Nc N : Fin 4 → ℕ) [∀ j, NeZero (Nc j)] :=
  treeLinkFinset (Nc := Nc) (Nf := N)

theorem axial_dimension (hN : ∀ i, N i = 2 * Nc i) :
    dim (tree Nc N) = 147 * ∏ i, Nc i := by
  change Fintype.card (NonTreeLink4D Nc N × Fin 3) = _
  rw [Fintype.card_prod, (card_tree_and_nonTree_links hN).2, Fintype.card_fin]
  ring

def axial (a : Link4D N → ℝ) (t : ℝ) (x : Point (dim (tree Nc N))) (τ : ℝ)
    (e : NonTreeLink4D Nc N) := field (tree Nc N) a t x τ e.1

theorem axial_extend (a : Link4D N → ℝ) (t : ℝ) (x : Point (dim (tree Nc N))) (τ : ℝ) :
    extendTreeOne (axial (Nc := Nc) a t x τ) = field (tree Nc N) a t x τ := by
  funext e
  unfold extendTreeOne
  split
  · rfl
  · rename_i h
    exact (field_fixed _ _ _ _ _ (Classical.byContradiction h)).symm

variable (hN : ∀ i, N i = 2 * Nc i) (b : Link4D Nc → ℝ)

def liftedAngle (e : Link4D N) : ℝ :=
  let p := (blockSiteEquiv hN).symm e.1
  if p.2 e.2 then b (p.1, e.2) else 0

theorem axial_center (t : ℝ) (x : Point (dim (tree Nc N))) :
    axial (Nc := Nc) (liftedAngle hN b) t x 0 = coarseBlockBg hN (target b t) := by
  funext e
  simp only [axial, field, perturbed, motion_origin, one_mul, angle, tree, e.2,
    ↓reduceIte, liftedAngle, coarseBlockBg, target]
  split <;> simp [su2DiagRot_zero]

include hN in
theorem axial_integral (c κ t : ℝ) :
    coarseBoltzmann4D SU2Group (stapledBlockKer SU2Group (Nf := N) chi c)
      chi κ (target b t) =
      ∫ W : NonTreeLink4D Nc N → SU2Group,
        stapledBlockKer SU2Group chi c (extendTreeOne W) (target b t) *
        wilsonBoltzmann4D chi κ (extendTreeOne W) ∂nonTreeHaar4D SU2Group Nc N :=
  coarseBoltzmann4D_stapled_eq_nonTree_integral SU2Group hN chi_cont
    (charPlaq_conj SU2Group su2FundRep) c κ _

theorem axial_density (a : Link4D N → ℝ) (c κ t : ℝ) (x : Point (dim (tree Nc N))) (τ : ℝ) :
    let W := axial (Nc := Nc) a t x τ
    stapledBlockKer SU2Group chi c (extendTreeOne W) (target b t) *
      wilsonBoltzmann4D chi κ (extendTreeOne W) =
    Real.exp (2 * κ * Fintype.card (Plaquette4D N) -
      κ * action (tree Nc N) a t x τ - kernelEnergy (tree Nc N) a b c (τ, t, x)) := by
  dsimp only
  rw [axial_extend]
  change _ * wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq κ _ = _
  rw [action_boltzmann, kernelEnergy, sample, sub_neg_eq_add, Real.exp_add,
    Real.exp_log (stapledBlockKer_pos SU2Group chi_cont c _ _), sub_eq_add_neg,
    ← neg_mul, Real.exp_add, mul_comm]

end Axial

/-! ## Uniform Taylor estimates on a fixed finite chart

The first coordinate is the inverse square root of the Wilson coupling.
The other coordinates are the background amplitude and the link variables.
Constants can depend on the finite torus, the chart and the fixed kernel.
-/

section Taylor

variable {D : ℕ}

theorem profile_bound {f : Profile D → ℝ} (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ t, |t| ≤ 1 →
      ∀ x : Point D, (∀ i, x i ∈ Set.Icc (-R) R) → |f (τ, t, x)| ≤ M := by
  have hc := isCompact_Icc (a := (-1 : ℝ)) (b := 1)
  have hp := hc.prod (hc.prod (BoxMarginalFirstAndSecondVariation4D.isCompact_boxSet D (-R) R))
  obtain ⟨M, hM⟩ := hp.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨|M|, abs_nonneg _, fun τ hτ t ht x hx ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hM (τ, t, x) ⟨hτ, abs_le.mp ht, fun i _ ↦ hx i⟩).trans (le_abs_self M)

theorem taylor_profile {f : Profile D → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ t, |t| ≤ 1 →
      ∀ x : Point D, (∀ i, x i ∈ Set.Icc (-R) R) →
      |f (τ, t, x) - ∑ k ∈ Finset.range (n + 1), τ ^ k * coefficient f k (t, x)| ≤
        M * τ ^ (n + 1) := by
  obtain ⟨M, hm, hb⟩ := profile_bound (partialD_smooth hf (n + 1)) R
  refine ⟨M / (n + 1).factorial, by positivity, fun τ hτ hu t ht x hx ↦ ?_⟩
  let g : ℝ → ℝ := fun r ↦ f (r, t, x)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.prodMk contDiff_const)
  have hh (j : ℕ) : iteratedDerivWithin j g (Set.uIcc 0 τ) 0 = iteratedDeriv j g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hτ.ne)
      ((contDiff_infty.mp hg j).contDiffAt) Set.left_mem_uIcc
  have hp : taylorWithinEval g n (Set.uIcc 0 τ) 0 τ =
      ∑ k ∈ Finset.range (n + 1), τ ^ k * coefficient f k (t, x) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hh, smul_eq_mul, sub_zero, coefficient, div_eq_mul_inv]
    dsimp only [g]
    ring
  obtain ⟨z, hz, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n)
    hτ.ne ((contDiff_infty.mp hg (n + 1)).contDiffOn)
  have hzm : z ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.uIoo_of_lt hτ] at hz
    exact ⟨by linarith [hz.1], hz.2.le.trans hu⟩
  have hd : |iteratedDeriv (n + 1) g z| ≤ M := hb z hzm t ht x hx
  rw [← hp, show f (τ, t, x) = g τ from rfl, he, sub_zero, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < τ ^ (n + 1)), abs_of_pos (by positivity :
      0 < ((n + 1).factorial : ℝ)), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)

end Taylor

section Centring

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ)

def centeredAction (τ : ℝ) : Family (dim S) := fun p ↦
  (action S a p.1 p.2 τ - action S a p.1 p.2 0 - τ * wilson S a 1 p) / τ ^ 2

theorem centeredAction_expansion (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ t, |t| ≤ 1 →
      ∀ x : Point (dim S), (∀ i, x i ∈ Set.Icc (-R) R) →
      |centeredAction S a τ (t, x) -
        (wilson S a 2 (t, x) + τ * wilson S a 3 (t, x) + τ ^ 2 * wilson S a 4 (t, x) +
          τ ^ 3 * wilson S a 5 (t, x))| ≤ M * τ ^ 4 := by
  let f : Profile (dim S) → ℝ := fun p ↦ action S a p.2.1 p.2.2 p.1
  obtain ⟨M, hm, hb⟩ := taylor_profile (f := f) (sample_action_smooth S a) 5 R
  refine ⟨M, hm, fun τ hτ hu t ht x hx ↦ ?_⟩
  have h := hb τ hτ hu t ht x hx
  have h0 : coefficient f 0 (t, x) = action S a t x 0 := by simp [coefficient, f]
  have hpos (n : ℕ) : coefficient f (n + 1) (t, x) = wilson S a (n + 1) (t, x) :=
    action_coeff S a t x (Nat.succ_pos _)
  simp only [show (5 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 from rfl, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, h0, hpos] at h
  dsimp only [f] at h
  rw [centeredAction, div_sub' (by positivity : τ ^ 2 ≠ 0), abs_div,
    abs_of_pos (by positivity : 0 < τ ^ 2), div_le_iff₀ (by positivity : 0 < τ ^ 2)]
  rw [show M * τ ^ 4 * τ ^ 2 = M * τ ^ (0 + 1 + 1 + 1 + 1 + 1 + 1) by ring]
  convert h using 2
  ring

variable [∀ j, NeZero (Nc j)] (b : Link4D Nc → ℝ) (c : ℝ)

def centeredKernel (τ : ℝ) : Family (dim S) := fun p ↦
  kernelEnergy S a b c (τ, p) - kernelEnergy S a b c (0, p)

theorem centeredKernel_expansion (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ t, |t| ≤ 1 →
      ∀ x : Point (dim S), (∀ i, x i ∈ Set.Icc (-R) R) →
      |centeredKernel S a b c τ (t, x) -
        (τ * induced S a b c 1 (t, x) + τ ^ 2 * induced S a b c 2 (t, x) +
          τ ^ 3 * induced S a b c 3 (t, x))| ≤ M * τ ^ 4 := by
  obtain ⟨M, hm, hb⟩ := taylor_profile (kernelEnergy_smooth S a b c) 3 R
  refine ⟨M, hm, fun τ hτ hu t ht x hx ↦ ?_⟩
  have h := hb τ hτ hu t ht x hx
  have h0 : coefficient (kernelEnergy S a b c) 0 (t, x) = kernelEnergy S a b c (0, t, x) :=
    by simp [coefficient]
  simp only [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, h0] at h
  unfold centeredKernel induced
  convert h using 2
  ring

end Centring

/-! ## Product density on the link cube -/

open Aperanton.LieExpHaarJacobian4D
  (chartToLie jacEucl continuous_jacEucl haarExpJacobian_zero)

theorem density_continuous : Continuous (haarExpJacobian : Tangent → ℝ) := by
  let L := chartToLie su2Subgroup isClosed_su2Subgroup
  have he : (haarExpJacobian : Tangent → ℝ) =
      jacEucl su2Subgroup isClosed_su2Subgroup ∘ L.symm := by
    funext X
    change _ = haarExpJacobian (L (L.symm X))
    rw [L.apply_symm_apply]
  rw [he]
  exact (continuous_jacEucl _ _).comp L.symm.continuous

section Density

variable {N : Fin 4 → ℕ} [∀ j, NeZero (N j)] (S : Finset (Link4D N))

def generator (x : Point (dim S)) (e : Link4D N) := tangent (charge S x e) (cartan S x e)

def density (τ : ℝ) (x : Point (dim S)) :=
  ∏ e : Link4D N, haarExpJacobian (τ • generator S x e)

theorem density_free (τ : ℝ) (x : Point (dim S)) :
    density S τ x = ∏ e : Free S, haarExpJacobian (τ • generator S x e.1) := by
  rw [density, ← Fintype.prod_subtype_mul_prod_subtype (fun e ↦ e ∈ S)]
  conv_lhs =>
    lhs
    rw [Finset.prod_eq_one (by
      intro e he
      simp [generator, charge, cartan, coord, e.2, tangent_zero, haarExpJacobian_zero])]
  rw [one_mul]

theorem generator_continuous (e : Link4D N) :
    Continuous (fun x ↦ generator S x e) := by
  have hc : ContDiff ℝ ∞ (fun x ↦ charge S x e) :=
    (charge_smooth S e).comp (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)
  have hv : ContDiff ℝ ∞ (fun x ↦ cartan S x e) :=
    (cartan_smooth S e).comp (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)
  exact (smooth_algebra hc hv).continuous.subtype_mk _

theorem density_cont (τ : ℝ) : Continuous (density S τ) :=
  continuous_finsetProd _ fun e _ ↦ density_continuous.comp
    ((continuous_const (y := τ)).smul (generator_continuous S e))

theorem coord_bound {R : ℝ} {x : Point (dim S)}
    (hx : ∀ i, x i ∈ Set.Icc (-R) R) (e : Link4D N) (i : Fin 3) :
    coord S x e i ^ 2 ≤ R ^ 2 := by
  unfold coord
  split
  · exact sq_le_sq' (hx _).1 (hx _).2
  · simpa using sq_nonneg R

theorem length_bound {R : ℝ} {x : Point (dim S)}
    (hx : ∀ i, x i ∈ Set.Icc (-R) R) (e : Link4D N) :
    lengthSq (charge S x e) (cartan S x e) ≤ 3 * R ^ 2 := by
  simp [lengthSq, charge, cartan, Complex.normSq_apply]
  nlinarith only [coord_bound S hx e 0, coord_bound S hx e 1, coord_bound S hx e 2]

theorem generator_bound {R : ℝ} (hr : 0 < R) {x : Point (dim S)}
    (hx : ∀ i, x i ∈ Set.Icc (-R) R) (e : Link4D N) :
    frobNorm (generator S x e).1 ≤ 3 * R := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [generator, tangent_length]
  nlinarith [length_bound S hx e]

theorem chart_radius {R : ℝ} (hr : 0 < R) {τ : ℝ} (hτ : 0 < τ)
    (hu : τ * (30 * R + 1) ≤ 1) {x : Point (dim S)}
    (hx : ∀ i, x i ∈ Set.Icc (-R) R) (e : Link4D N) :
    |τ| * frobNorm (generator S x e).1 ≤ 1 / 10 := by
  rw [abs_of_pos hτ]
  exact (mul_le_mul_of_nonneg_left (generator_bound S hr hx e) hτ.le).trans (by linarith)

theorem chart_density_pos {R : ℝ} (hr : 0 < R) {τ : ℝ} (hτ : 0 < τ)
    (hu : τ * (30 * R + 1) ≤ 1) {x : Point (dim S)}
    (hx : ∀ i, x i ∈ Set.Icc (-R) R) (e : Link4D N) :
    0 < haarExpJacobian (τ • generator S x e) :=
  haarExpJacobian_pos ((frobNorm_smul τ _).trans_le (chart_radius S hr hτ hu hx e))

theorem density_pos {R : ℝ} (hr : 0 < R) {τ : ℝ} (hτ : 0 < τ)
    (hu : τ * (30 * R + 1) ≤ 1) {x : Point (dim S)}
    (hx : ∀ i, x i ∈ Set.Icc (-R) R) : 0 < density S τ x :=
  Finset.prod_pos fun e _ ↦ chart_density_pos S hr hτ hu hx e

theorem density_expansion {R : ℝ} (hr : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 < τ → τ * (30 * R + 1) ≤ 1 → ∀ t : ℝ,
      ∀ x : Point (dim S), (∀ i, x i ∈ Set.Icc (-R) R) →
      |-Real.log (density S τ x) - τ ^ 2 * jac S (t, x)| ≤ M * τ ^ 4 := by
  obtain ⟨C, hc, hC⟩ := haar_term
  refine ⟨Fintype.card (Link4D N) * C * (3 * R ^ 2) ^ 2, by positivity, fun τ hτ hu t x hx ↦ ?_⟩
  have hpos := chart_density_pos S hr hτ hu hx
  rw [density, Real.log_prod (fun e _ ↦ (hpos e).ne'), ← Finset.sum_neg_distrib,
    jac, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : ∑ _e : Link4D N, C * τ ^ 4 * (3 * R ^ 2) ^ 2 =
      Fintype.card (Link4D N) * C * (3 * R ^ 2) ^ 2 * τ ^ 4 := by
    rw [Finset.sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [← he]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  refine (hC (charge S x e) (cartan S x e) τ (chart_radius S hr hτ hu hx e)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
      (length_bound S hx e) 2) (by positivity)

end Density

/-! ## Pairing opposite link fluctuations

The order-three term in the scaled exponent is odd. Pairing the two
weights before comparison gains one full power of the small parameter.
-/

theorem sinh_ratio_bound (x : ℝ) : |Real.sinh x / Real.cosh x| ≤ |x| := by
  have hd (s : ℝ) : HasDerivAt (fun y ↦ Real.sinh y / Real.cosh y)
      (1 / Real.cosh s ^ 2) s := by
    have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
    rwa [← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at h
  have hb (s : ℝ) : ‖1 / Real.cosh s ^ 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.cosh s ^ 2)]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (one_le_pow₀ (Real.one_le_cosh s)) |>.trans_eq (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hd s).hasDerivWithinAt) (fun s _ ↦ hb s) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ 0) (Set.mem_univ x)
  simpa only [Real.sinh_zero, zero_div, sub_zero, one_mul, Real.norm_eq_abs] using h

theorem log_cosh_change (x z : ℝ) :
    |Real.log (Real.cosh (x + z)) - Real.log (Real.cosh x)| ≤ (|x| + |z|) * |z| := by
  let M := |x| + |z|
  have hb (s : ℝ) (hs : s ∈ Set.Icc (-M) M) : ‖Real.sinh s / Real.cosh s‖ ≤ M :=
    (sinh_ratio_bound s).trans (abs_le.mpr hs)
  have hx : x ∈ Set.Icc (-M) M := abs_le.mp (le_add_of_nonneg_right (abs_nonneg _))
  have hz : x + z ∈ Set.Icc (-M) M := abs_le.mp (abs_add_le _ _)
  have hd (s : ℝ) : HasDerivAt (fun s ↦ Real.log (Real.cosh s)) (Real.sinh s / Real.cosh s) s :=
    (Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne'
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hd s).hasDerivWithinAt) hb (convex_Icc _ _) hx hz
  simpa only [add_sub_cancel_left, Real.norm_eq_abs] using h

theorem odd_change {u w τ M L : ℝ} (hτ : 0 < τ) (hu : τ ≤ 1) (hm : |u| ≤ M) (hl : |w| ≤ L) :
    |Real.log (Real.cosh (τ * u + τ ^ 3 * w)) - Real.log (Real.cosh (τ * u))| ≤
      (M + L) * L * τ ^ 4 := by
  refine (log_cosh_change _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos (by positivity : 0 < τ ^ 3)]
  have hL := (abs_nonneg _).trans hl
  have hM := (abs_nonneg _).trans hm
  have h₁ : τ ^ 3 * |w| ≤ τ ^ 3 * L := mul_le_mul_of_nonneg_left hl (by positivity)
  have h₂ : τ ^ 3 * L ≤ τ * L :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one hτ.le hu (by decide)) hL
  calc
    _ ≤ (τ * M + τ * L) * (τ ^ 3 * L) :=
      mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hm hτ.le) (h₁.trans h₂))
        h₁ (by positivity) (by positivity)
    _ = _ := by ring

def pair (q u : ℝ) := Real.exp (-(q + u)) + Real.exp (-(q - u))

theorem pair_eq (q u : ℝ) :
    pair q u = 2 * Real.exp (-q + Real.log (Real.cosh u)) := by
  rw [Real.exp_add, Real.exp_log (Real.cosh_pos u), Real.cosh_eq, pair,
    show -(q + u) = -q + -u by ring, show -(q - u) = -q + u by ring,
    Real.exp_add, Real.exp_add]
  ring

theorem pair_change {q u z d : ℝ}
    (h : |Real.log (Real.cosh (u + z)) - Real.log (Real.cosh u)| ≤ d) :
    Real.exp (-d) * pair q u ≤ pair q (u + z) ∧
      pair q (u + z) ≤ Real.exp d * pair q u := by
  rw [pair_eq, pair_eq, mul_left_comm (Real.exp (-d)), mul_left_comm (Real.exp d),
    ← Real.exp_add, ← Real.exp_add]
  rcases abs_le.mp h with ⟨hl, hu⟩
  constructor <;> apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2) <;>
    rw [Real.exp_le_exp] <;> linarith

def Within (d a b : ℝ) : Prop := Real.exp (-d) * b ≤ a ∧ a ≤ Real.exp d * b

section Comparisons

variable {d r a b c u v : ℝ}

theorem Within.add (h : Within d a b) (g : Within d u v) : Within d (a + u) (b + v) := by
  unfold Within
  rw [mul_add, mul_add]
  exact ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

theorem Within.trans (h : Within d a b) (g : Within r b c) : Within (d + r) a c := by
  unfold Within
  rw [show -(d + r) = -d + -r by ring, Real.exp_add, Real.exp_add, mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left g.1 (Real.exp_pos _).le).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_left g.2 (Real.exp_pos _).le)⟩

theorem Within.of_energy (h : |a - b| ≤ d) : Within d (Real.exp (-a)) (Real.exp (-b)) := by
  rcases abs_le.mp h with ⟨hl, hu⟩
  unfold Within
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith

theorem Within.pos (h : Within d a b) (hb : 0 < b) : 0 < a :=
  (mul_pos (Real.exp_pos _) hb).trans_le h.1

theorem Within.logs (h : Within d a b) (hb : 0 < b) : |Real.log a - Real.log b| ≤ d := by
  have ha := h.pos hb
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hb) h.1
  have hu := Real.log_le_log ha h.2
  rw [Real.log_mul (Real.exp_pos _).ne' hb.ne', Real.log_exp] at hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Within.freeEnergy (h : Within d a b) (hb : 0 < b) (hc : 0 < c) :
    |-Real.log (a / c) - -Real.log (b / c)| ≤ d := by
  rw [Real.log_div (h.pos hb).ne' hc.ne', Real.log_div hb.ne' hc.ne',
    show -(Real.log a - Real.log c) - -(Real.log b - Real.log c) =
      -(Real.log a - Real.log b) by ring, abs_neg]
  exact h.logs hb

end Comparisons

open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D (boxIterIntegral_neg_symm)
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D (boxIterIntegral_add_cont)
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
  (boxIterIntegral_const_mul_left boxIterIntegral_pos_of_continuous_pos)
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D (boxIterIntegral_mono_on_box)

section PairIntegration

variable {D : ℕ} {R d : ℝ} {f g : Point D → ℝ}

theorem pair_integral (hf : Continuous f) :
    boxIterIntegral D (-R) R (fun x ↦ f x + f (-x)) = 2 * boxIterIntegral D (-R) R f := by
  have hn : Continuous (fun x ↦ f (-x)) := hf.comp continuous_neg
  rw [boxIterIntegral_add_cont D hf hn, boxIterIntegral_neg_symm, two_mul]

theorem pair_upper (hr : 0 < R) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : Point D, (∀ i, x i ∈ Set.Icc (-R) R) →
      f x + f (-x) ≤ Real.exp d * (g x + g (-x))) :
    boxIterIntegral D (-R) R f ≤ Real.exp d * boxIterIntegral D (-R) R g := by
  have hc : Continuous (fun x ↦ f x + f (-x)) := hf.add (hf.comp continuous_neg)
  have he : Continuous (fun x ↦ g x + g (-x)) := hg.add (hg.comp continuous_neg)
  have hu : Continuous (fun x ↦ Real.exp d * (g x + g (-x))) := continuous_const.mul he
  have hle := boxIterIntegral_mono_on_box (by linarith : -R ≤ R) D hc hu h
  rw [boxIterIntegral_const_mul_left _ _ _ _ he, pair_integral hf, pair_integral hg] at hle
  linarith only [hle]

theorem pair_bounds (hr : 0 < R) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : Point D, (∀ i, x i ∈ Set.Icc (-R) R) →
      Within d (f x + f (-x)) (g x + g (-x))) :
    Within d (boxIterIntegral D (-R) R f) (boxIterIntegral D (-R) R g) := by
  refine ⟨?_, pair_upper hr hf hg fun x hx ↦ (h x hx).2⟩
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  refine pair_upper hr hg hf fun x hx ↦ ?_
  have h₀ := (h x hx).1
  rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h₀

theorem neg_in_box {x : Point D} (hx : ∀ i, x i ∈ Set.Icc (-R) R) :
    ∀ i, (-x) i ∈ Set.Icc (-R) R := by
  intro i
  exact abs_le.mp (by rw [Pi.neg_apply, abs_neg]; exact abs_le.mpr (hx i))

end PairIntegration

/-! ## The centered block weight with its exact Jacobian -/

section ExactWeight

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ) (c : ℝ)

def exactWeight (τ t : ℝ) (x : Point (dim S)) :=
  Real.exp (-(centeredAction S a τ (t, x) + centeredKernel S a b c τ (t, x))) * density S τ x

def exactEnergy (τ t : ℝ) (x : Point (dim S)) :=
  centeredAction S a τ (t, x) + centeredKernel S a b c τ (t, x) - Real.log (density S τ x)

theorem exactWeight_cont (τ t : ℝ) : Continuous (exactWeight S a b c τ t) := by
  have hi (r : ℝ) : Continuous (fun x : Point (dim S) ↦ (r, t, x)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hx (r : ℝ) : Continuous (fun x ↦ action S a t x r) :=
    by simpa only [Function.comp_def] using (sample_action_smooth S a).continuous.comp (hi r)
  have hk (r : ℝ) : Continuous (fun x ↦ kernelEnergy S a b c (r, t, x)) :=
    (kernelEnergy_smooth S a b c).continuous.comp (hi r)
  have hs : Continuous (fun x ↦ centeredAction S a τ (t, x)) :=
    (((hx τ).sub (hx 0)).sub ((continuous_const (y := τ)).mul
      (smooth_slice (wilson_smooth S a 1) t).continuous)).div_const (τ ^ 2)
  exact (Real.continuous_exp.comp (hs.add ((hk τ).sub (hk 0))).neg).mul (density_cont S τ)

theorem exactWeight_eq {R : ℝ} (hr : 0 < R) {τ : ℝ} (hτ : 0 < τ)
    (hu : τ * (30 * R + 1) ≤ 1) (t : ℝ) {x : Point (dim S)}
    (hx : ∀ i, x i ∈ Set.Icc (-R) R) :
    exactWeight S a b c τ t x = Real.exp (-exactEnergy S a b c τ t x) := by
  rw [exactWeight, exactEnergy, neg_sub, sub_eq_add_neg, Real.exp_add,
    Real.exp_log (density_pos S hr hτ hu hx), mul_comm]

def thirdVertex := wilson S a 5 + induced S a b c 3

theorem third_smooth : ContDiff ℝ ∞ (thirdVertex S a b c) :=
  (wilson_smooth S a 5).add (induced_smooth S a b c 3)

theorem third_reverse (t : ℝ) (x : Point (dim S)) :
    thirdVertex S a b c (t, -x) = -thirdVertex S a b c (t, x) := by
  simp only [thirdVertex, Pi.add_apply, wilson_parity, induced_parity,
    (by decide : Odd 5).neg_one_pow, (by decide : Odd 3).neg_one_pow, neg_one_mul]
  ring

def baseEnergy (τ t : ℝ) (x : Point (dim S)) :=
  wilson S a 2 (t, x) + τ ^ 2 * evenVertex S a b c (t, x)

def perturbation (τ t : ℝ) (x : Point (dim S)) :=
  τ * oddVertex S a b c (t, x) + τ ^ 3 * thirdVertex S a b c (t, x)

theorem base_even (τ t : ℝ) (x : Point (dim S)) :
    baseEnergy S a b c τ t (-x) = baseEnergy S a b c τ t x := by
  rw [baseEnergy, quadratic_even, even_reverse, baseEnergy]

theorem perturbation_odd (τ t : ℝ) (x : Point (dim S)) :
    perturbation S a b c τ t (-x) = -perturbation S a b c τ t x := by
  rw [perturbation, odd_reverse, third_reverse, perturbation]
  ring

theorem energy_expansion {R : ℝ} (hr : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 < τ → τ * (30 * R + 1) ≤ 1 → ∀ t, |t| ≤ 1 →
      ∀ x : Point (dim S), (∀ i, x i ∈ Set.Icc (-R) R) →
      |exactEnergy S a b c τ t x -
        (baseEnergy S a b c τ t x + perturbation S a b c τ t x)| ≤ M * τ ^ 4 := by
  obtain ⟨A, ha, hA⟩ := centeredAction_expansion S a R
  obtain ⟨B, hb, hB⟩ := centeredKernel_expansion S a b c R
  obtain ⟨D, hd, hD⟩ := density_expansion S hr
  refine ⟨A + B + D, by positivity, fun τ hτ hu t ht x hx ↦ ?_⟩
  have h₁ : τ ≤ 1 := by nlinarith
  have he := abs_le.mp (hA τ hτ h₁ t ht x hx)
  have hk := abs_le.mp (hB τ hτ h₁ t ht x hx)
  have hj := abs_le.mp (hD τ hτ hu t x hx)
  simp only [exactEnergy, baseEnergy, perturbation, evenVertex, oddVertex,
    thirdVertex, quartic, Pi.add_apply]
  exact abs_le.mpr ⟨by linarith only [he.1, hk.1, hj.1], by linarith only [he.2, hk.2, hj.2]⟩

def approxWeight (τ t : ℝ) (x : Point (dim S)) :=
  Real.exp (-(baseEnergy S a b c τ t x + τ * oddVertex S a b c (t, x)))

theorem approxWeight_cont (τ t : ℝ) : Continuous (approxWeight S a b c τ t) := by
  have hh := (smooth_slice (wilson_smooth S a 2) t).continuous
  have hu := (smooth_slice (odd_smooth S a b c) t).continuous
  have hv := (smooth_slice (even_smooth S a b c) t).continuous
  exact Real.continuous_exp.comp ((hh.add ((continuous_const (y := τ ^ 2)).mul hv)).add
    ((continuous_const (y := τ)).mul hu)).neg

theorem approxWeight_pair (τ t : ℝ) (x : Point (dim S)) :
    approxWeight S a b c τ t x + approxWeight S a b c τ t (-x) =
      pair (baseEnergy S a b c τ t x) (τ * oddVertex S a b c (t, x)) := by
  simp only [approxWeight, base_even, odd_reverse, mul_neg, ← sub_eq_add_neg, pair]

theorem weight_comparison {R : ℝ} (hr : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ * (30 * R + 1) ≤ 1 → ∀ t, |t| ≤ 1 →
      Within (C * τ ^ 4)
        (boxIterIntegral (dim S) (-R) R (exactWeight S a b c τ t))
        (boxIterIntegral (dim S) (-R) R (approxWeight S a b c τ t)) := by
  obtain ⟨C, hc, hC⟩ := energy_expansion S a b c hr
  obtain ⟨M, hm, hM⟩ := family_bound (odd_smooth S a b c) R
  obtain ⟨L, hl, hL⟩ := family_bound (third_smooth S a b c) R
  refine ⟨C + (M + L) * L, by positivity, fun τ hτ hu t ht ↦ ?_⟩
  have h₁ : τ ≤ 1 := by nlinarith
  apply pair_bounds hr (exactWeight_cont S a b c τ t) (approxWeight_cont S a b c τ t)
  intro x hx
  have h := (Within.of_energy (hC τ hτ hu t ht x hx)).add
    (Within.of_energy (hC τ hτ hu t ht (-x) (neg_in_box hx)))
  rw [base_even, perturbation_odd, ← sub_eq_add_neg] at h
  rw [add_mul, approxWeight_pair, exactWeight_eq S a b c hr hτ hu t hx,
    exactWeight_eq S a b c hr hτ hu t (neg_in_box hx)]
  exact h.trans (pair_change (odd_change hτ h₁ (hM t ht x hx) (hL t ht x hx)))

end ExactWeight

/-! ## Fourth-order error for the centered integral -/

def stepSize (κ : ℝ) := (Real.sqrt κ)⁻¹

theorem size_sq {κ : ℝ} (hκ : 0 < κ) : stepSize κ ^ 2 = κ⁻¹ := by
  rw [stepSize, inv_pow, Real.sq_sqrt hκ.le]

theorem size_four {κ : ℝ} (hκ : 0 < κ) : stepSize κ ^ 4 = (κ ^ 2)⁻¹ := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, size_sq hκ, inv_pow]

theorem size_small {κ R : ℝ} (hr : 0 < R) (hb : (30 * R + 1) ^ 2 ≤ κ) :
    0 < κ ∧ 0 < stepSize κ ∧ stepSize κ * (30 * R + 1) ≤ 1 := by
  have hp : 0 < κ := lt_of_lt_of_le (by positivity) hb
  unfold stepSize
  refine ⟨hp, by positivity, ?_⟩
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hp), mul_one]
  exact Real.le_sqrt_of_sq_le hb

section Integral

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ) (c : ℝ)

def freeEnergy (R κ t : ℝ) :=
  -Real.log (boxIterIntegral (dim S) (-R) R (exactWeight S a b c (stepSize κ) t) /
    boxIntegral R (fun p ↦ Real.exp (-wilson S a 2 p)) t)

theorem approx_integral (R : ℝ) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    boxIterIntegral (dim S) (-R) R (approxWeight S a b c (stepSize κ) t) =
    boxIntegral R (fun p ↦ Real.exp (-(wilson S a 2 p +
      oddVertex S a b c p / Real.sqrt κ + evenVertex S a b c p / κ))) t := by
  unfold boxIntegral
  congr 1
  funext x
  rw [approxWeight, baseEnergy, size_sq hκ, stepSize]
  congr 2
  ring

theorem approx_pos {R : ℝ} (hr : 0 < R) (τ t : ℝ) :
    0 < boxIterIntegral (dim S) (-R) R (approxWeight S a b c τ t) := by
  have hh := (smooth_slice (wilson_smooth S a 2) t).continuous
  have hu := (smooth_slice (odd_smooth S a b c) t).continuous
  have hv := (smooth_slice (even_smooth S a b c) t).continuous
  exact boxPartition_pos (by linarith : -R < R)
    ((hh.add ((continuous_const (y := τ ^ 2)).mul hv)).add ((continuous_const (y := τ)).mul hu))

theorem freeEnergy_comparison {R : ℝ} (hr : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, (30 * R + 1) ^ 2 ≤ κ → ∀ t, |t| ≤ 1 →
      |freeEnergy S a b c R κ t -
        truncatedFreeEnergy R κ (wilson S a 2) (oddVertex S a b c) (evenVertex S a b c) t| ≤
        C / κ ^ 2 := by
  obtain ⟨C, hc, hC⟩ := weight_comparison S a b c hr
  refine ⟨C, hc, fun κ hb t ht ↦ ?_⟩
  obtain ⟨hκ, hτ, hu⟩ := size_small hr hb
  have hv : 0 < boxIntegral R (fun p ↦ Real.exp (-wilson S a 2 p)) t :=
    boxPartition_pos (by linarith : -R < R) (smooth_slice (wilson_smooth S a 2) t).continuous
  have h := (hC _ hτ hu t ht).freeEnergy (approx_pos S a b c hr _ t) hv
  rw [approx_integral S a b c R hκ t, size_four hκ, ← div_eq_mul_inv] at h
  exact h

/-- For every finite pair of doubled tori the normalized stapled Wilson weight
on this chart has a two-loop response given by the connected curvature.
The bound is simultaneous in amplitude and coupling. -/
theorem freeEnergy_response (hN : ∀ i, N i = 2 * Nc i) {R : ℝ} (hr : 0 < R) :
    ∃ C D K : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < K ∧
      ∀ κ : ℝ, K ≤ κ → ∀ t : ℝ, |t| ≤ 1 →
      |freeEnergy S a b c R κ t - freeEnergy S a b c R κ 0 -
        (-(1 / 2 * blockCurvature S a b c R * t ^ 2)) / κ| ≤
          C * t ^ 4 / κ + D / κ ^ 2 := by
  obtain ⟨E, he, hE⟩ := freeEnergy_comparison S a b c hr
  obtain ⟨C, M, L, hc, hm, hl, h⟩ := block_truncated S a b c hN hr
  refine ⟨C, tail M L + 2 * E, max (threshold M L) ((30 * R + 1) ^ 2), hc,
    by unfold tail; positivity, lt_max_of_lt_right (by positivity), fun κ hb t ht ↦ ?_⟩
  have h₁ := abs_le.mp (hE κ (le_of_max_le_right hb) t ht)
  have h₀ := abs_le.mp (hE κ (le_of_max_le_right hb) 0 (by norm_num))
  have hp := abs_le.mp (h t ht κ (le_of_max_le_left hb))
  rw [add_div, mul_div_assoc 2 E]
  exact abs_le.mpr ⟨by linarith only [hp.1, h₁.1, h₀.2],
    by linarith only [hp.2, h₁.2, h₀.1]⟩

end Integral

open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
  (boxProbExpect_parity_twoLoop_logRatio_le)

section Absolute

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ) (c : ℝ)

theorem freeEnergy_exact_coefficient {R : ℝ} (hr : 0 < R) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 < K ∧
      ∀ κ : ℝ, K ≤ κ → ∀ t : ℝ, |t| ≤ 1 →
      |freeEnergy S a b c R κ t + blockCoefficient S a b c R t / κ| ≤ D / κ ^ 2 := by
  obtain ⟨E, he, hE⟩ := freeEnergy_comparison S a b c hr
  obtain ⟨M, hm, hM⟩ := family_bound (odd_smooth S a b c) R
  obtain ⟨L, hl, hL⟩ := family_bound (even_smooth S a b c) R
  let C := 5 * (M + L + 1) ^ 4 * Real.exp (M + L)
  refine ⟨E + C, max (threshold M L) ((30 * R + 1) ^ 2),
    by unfold C; positivity, lt_max_of_lt_right (by positivity), fun κ hb t ht ↦ ?_⟩
  have hh : threshold M L ≤ κ := le_of_max_le_left hb
  have h := boxProbExpect_parity_twoLoop_logRatio_le hr hm hl hh
    (smooth_slice (wilson_smooth S a 2) t).continuous
    (smooth_slice (odd_smooth S a b c) t).continuous
    (smooth_slice (even_smooth S a b c) t).continuous
    (quadratic_even S a t) (odd_reverse S a b c t) (even_reverse S a b c t)
    (hM t ht) (hL t ht)
  let T := truncatedFreeEnergy R κ (wilson S a 2) (oddVertex S a b c) (evenVertex S a b c) t
  have hu : |T + blockCoefficient S a b c R t / κ| ≤ C / κ ^ 2 := by
    rw [← abs_neg, show -(T + blockCoefficient S a b c R t / κ) =
      -T - blockCoefficient S a b c R t / κ by ring]
    unfold T truncatedFreeEnergy
    rw [neg_neg]
    exact h
  have hv : |freeEnergy S a b c R κ t - T| ≤ E / κ ^ 2 :=
    hE κ (le_of_max_le_right hb) t ht
  rw [add_div]
  rw [← sub_neg_eq_add]
  refine (abs_sub_le _ T _).trans (add_le_add hv ?_)
  rwa [sub_neg_eq_add]

end Absolute

/-! ## Joint smoothness after integration

Control of a scalar Taylor remainder need not control its background
derivatives. We use a smooth extension through zero coupling parameter
and factor the vanishing order before differentiating.
-/

section DifferentiatingIntegrals

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def firstPartial (f : E × F → V) (p : E × F) : E →L[ℝ] V :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E F)

theorem firstPartial_smooth {f : E × F → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (firstPartial f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_comp contDiff_const

theorem firstPartial_spec {f : E × F → V} (hf : ContDiff ℝ ∞ f) (x : E) (y : F) :
    HasFDerivAt (fun z ↦ f (z, y)) (firstPartial f (x, y)) x := by
  have hi : HasFDerivAt (fun z ↦ (z, y)) (ContinuousLinearMap.inl ℝ E F) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact ((contDiff_infty_iff_fderiv.mp hf).1 (x, y)).hasFDerivAt.comp x hi

variable [FiniteDimensional ℝ E] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure F} [IsLocallyFiniteMeasure μ] {K : Set F}

theorem compact_integral_deriv (hK : IsCompact K) {f : E × F → V}
    (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (fun z ↦ ∫ y in K, f (z, y) ∂μ)
      (∫ y in K, firstPartial f (x, y) ∂μ) x := by
  have hd := (firstPartial_smooth hf).continuous
  have hc (z : E) : Continuous (fun y ↦ f (z, y)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hp : Continuous (fun y ↦ firstPartial f (x, y)) :=
    hd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hm⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
    hd.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun z y ↦ f (z, y)) (F' := fun z y ↦ firstPartial f (z, y)) (bound := fun _ ↦ M)
    (Metric.closedBall_mem_nhds x (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun z ↦ (hc z).aestronglyMeasurable)
    ((hc x).continuousOn.integrableOn_compact hK) hp.aestronglyMeasurable
  · exact ae_restrict_of_forall_mem hK.measurableSet fun y hy z hz ↦ hm (z, y) ⟨hz, hy⟩
  · exact (continuous_const (y := M)).continuousOn.integrableOn_compact hK
  · exact Eventually.of_forall fun y z _ ↦ firstPartial_spec hf z y

theorem compact_integral_smooth (hK : IsCompact K) {f : E × F → V}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z ↦ ∫ y in K, f (z, y) ∂μ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (compact_integral_deriv (μ := μ) hK hf x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (compact_integral_deriv (μ := μ) hK hf x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun z ↦ ∫ y in K, f (z, y) ∂μ) =
        fun z ↦ ∫ y in K, firstPartial f (z, y) ∂μ from
      funext fun z ↦ (compact_integral_deriv hK hf z).fderiv]
    exact ih (firstPartial_smooth hf)

theorem unit_interval_smooth {f : E × ℝ → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z ↦ ∫ s in (0 : ℝ)..1, f (z, s)) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact compact_integral_smooth isCompact_Icc hf

end DifferentiatingIntegrals

section Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slopeAtZero (f : ℝ × E → ℝ) (p : ℝ × E) :=
  ∫ s in (0 : ℝ)..1, rate f (s * p.1, p.2)

theorem slope_smooth [FiniteDimensional ℝ E] {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (slopeAtZero f) := by
  have h : ContDiff ℝ ∞ (fun p : (ℝ × E) × ℝ ↦ (p.2 * p.1.1, p.1.2)) :=
    (contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd
  exact unit_interval_smooth (f := fun p : (ℝ × E) × ℝ ↦ rate f (p.2 * p.1.1, p.1.2))
    ((rate_smooth hf).comp h)

theorem slope_zero (f : ℝ × E → ℝ) (x : E) : slopeAtZero f (0, x) = rate f (0, x) := by
  simp [slopeAtZero]

theorem slope_formula {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : E) :
    r * slopeAtZero f (r, x) = f (r, x) - f (0, x) := by
  have hd (s : ℝ) :
      HasDerivAt (fun u ↦ f (u * r, x)) (r * rate f (s * r, x)) s := by
    have h := (rate_deriv hf (s * r) x).comp s ((hasDerivAt_id' s).mul_const r)
    simpa only [Function.comp_def, one_mul, mul_one, mul_comm] using h
  have hc : Continuous (fun s ↦ r * rate f (s * r, x)) :=
    continuous_const.mul ((rate_smooth hf).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const))
  rw [slopeAtZero, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (hc.intervalIntegrable _ _), one_mul, zero_mul]

theorem double_slope [FiniteDimensional ℝ E] {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    {r : ℝ} (hr : r ≠ 0) (x : E) :
    slopeAtZero (slopeAtZero f) (r, x) =
      (f (r, x) - f (0, x) - r * rate f (0, x)) / r ^ 2 := by
  rw [eq_div_iff (pow_ne_zero _ hr), sq, mul_comm, mul_assoc r r,
    slope_formula (slope_smooth hf), slope_zero, mul_sub, slope_formula hf]

end Division

/-! ## Smoothness of the Jacobian through the adjoint integral -/

open Aperanton.LieExpHaarJacobian4D
  (adKer adIntegral lieBasis isFrobOrthonormal_lieBasis span_lieBasis
    haarExpJacobian_eq_det_jacMat jacMat)

section Adjoint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_real_det {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ i j, ContDiff ℝ ∞ (fun p ↦ A p i j)) :
    ContDiff ℝ ∞ (fun p ↦ (A p).det) := by
  simp only [Matrix.det_apply']
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  exact contDiff_prod (f := fun i p ↦ A p (σ i) i) fun i _ ↦ h _ _

theorem smooth_adIntegral (Y : Square 2) :
    ContDiff ℝ ∞ (fun X : Square 2 ↦ adIntegral X Y) := by
  have h : ContDiff ℝ ∞ (fun p : Square 2 × ℝ ↦ adKer p.1 Y p.2) :=
    ((smooth_exp.comp (contDiff_snd.smul contDiff_fst.neg)).mul
      (contDiff_const (c := Y))).mul (smooth_exp.comp (contDiff_snd.smul contDiff_fst))
  exact unit_interval_smooth h

theorem smooth_density_lie {X : E → Tangent}
    (hx : ContDiff ℝ ∞ (fun p ↦ (X p).1)) :
    ContDiff ℝ ∞ (fun p ↦ haarExpJacobian (X p)) := by
  let e := lieBasis su2Subgroup isClosed_su2Subgroup
  let T := fun p i ↦ frobInner (e i).1 (X p).1
  have he (p : E) : haarExpJacobian (X p) = (jacMat e (T p)).det :=
    haarExpJacobian_eq_det_jacMat e (isFrobOrthonormal_lieBasis _ _)
      (span_lieBasis _ _) (X p) (T p) (span_lieBasis _ _ _)
  simp_rw [he]
  refine smooth_real_det fun i j ↦ ?_
  have hp : SimpleLieMatrixReduction4D.linComb e ∘ T = fun p ↦ (X p).1 :=
    funext fun p ↦ (span_lieBasis su2Subgroup isClosed_su2Subgroup (X p)).symm
  have ha : ContDiff ℝ ∞ (SimpleLieMatrixReduction4D.linComb e ∘ T) := hp.symm ▸ hx
  exact smooth_trace ((contDiff_const (c := (e i).1ᴴ)).mul
    ((smooth_adIntegral (e j).1).comp ha))

end Adjoint

section Joint

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] (S : Finset (Link4D N))
    (a : Link4D N → ℝ)

theorem full_density_smooth :
    ContDiff ℝ ∞ (fun p : Profile (dim S) ↦ density S p.1 p.2.2) := by
  unfold density
  refine contDiff_prod (f := fun e (p : Profile (dim S)) ↦
    haarExpJacobian (p.1 • generator S p.2.2 e)) fun e _ ↦ ?_
  exact smooth_density_lie (X := fun p : Profile (dim S) ↦ p.1 • generator S p.2.2 e)
    (contDiff_fst.smul ((smooth_algebra (charge_smooth S e) (cartan_smooth S e)).comp contDiff_snd))

def actionProfile (p : Profile (dim S)) := action S a p.2.1 p.2.2 p.1

def extendedAction := slopeAtZero (slopeAtZero (actionProfile S a))

theorem extendedAction_smooth : ContDiff ℝ ∞ (extendedAction S a) :=
  slope_smooth (slope_smooth (sample_action_smooth S a))

theorem action_tangent (t : ℝ) (x : Point (dim S)) :
    rate (actionProfile S a) (0, t, x) = wilson S a 1 (t, x) := by
  have h := action_coeff S a t x (by decide : 0 < 1)
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at h
  exact (rate_deriv (f := actionProfile S a) (sample_action_smooth S a) 0 (t, x)).deriv.symm.trans h

theorem extendedAction_eq {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) (x : Point (dim S)) :
    extendedAction S a (τ, t, x) = centeredAction S a τ (t, x) := by
  rw [extendedAction, double_slope (f := actionProfile S a) (sample_action_smooth S a) hτ,
    action_tangent]
  rfl

variable [∀ j, NeZero (Nc j)] (b : Link4D Nc → ℝ) (c : ℝ)

def extendedWeight (p : Profile (dim S)) :=
  Real.exp (-(extendedAction S a p + centeredKernel S a b c p.1 p.2)) * density S p.1 p.2.2

theorem extendedWeight_smooth : ContDiff ℝ ∞ (extendedWeight S a b c) := by
  have hk := kernelEnergy_smooth S a b c
  have hn : ContDiff ℝ ∞ (fun p : Profile (dim S) ↦ centeredKernel S a b c p.1 p.2) :=
    hk.sub (hk.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd))
  exact ((extendedAction_smooth S a).add hn).neg.exp.mul (full_density_smooth S)

theorem extendedWeight_eq {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) (x : Point (dim S)) :
    extendedWeight S a b c (τ, t, x) = exactWeight S a b c τ t x := by
  rw [extendedWeight, extendedAction_eq S a hτ]
  rfl

end Joint

open Aperanton.BoxIterIntegralProductMeasureBridge4D (boxIterIntegral_eq_setIntegral boxSet)
open Aperanton.BoxMarginalFirstAndSecondVariation4D (isCompact_boxSet)

theorem profile_integral_smooth {D : ℕ} {f : Profile D → ℝ}
    (hf : ContDiff ℝ ∞ f) {R : ℝ} (hr : 0 < R) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      boxIterIntegral D (-R) R (fun x ↦ f (p.1, p.2, x))) := by
  let F : (ℝ × ℝ) × Point D → ℝ := fun p ↦ f (p.1.1, p.1.2, p.2)
  have hF : ContDiff ℝ ∞ F :=
    hf.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  have he (p : ℝ × ℝ) :
      boxIterIntegral D (-R) R (fun x ↦ f (p.1, p.2, x)) =
      ∫ x in boxSet D (-R) R, F (p, x) :=
    boxIterIntegral_eq_setIntegral (by linarith : -R ≤ R) D
      (hF.continuous.comp (continuous_const.prodMk continuous_id))
  simp_rw [he]
  exact compact_integral_smooth (isCompact_boxSet D (-R) R) hF

section SmoothRatio

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ) (c : ℝ)

def relativeWeight (R : ℝ) (p : ℝ × ℝ) :=
  boxIterIntegral (dim S) (-R) R (fun x ↦ extendedWeight S a b c (p.1, p.2, x)) /
    boxIntegral R (fun q ↦ Real.exp (-wilson S a 2 q)) p.2

theorem relativeWeight_smooth {R : ℝ} (hr : 0 < R) :
    ContDiff ℝ ∞ (relativeWeight S a b c R) := by
  have hz : ContDiff ℝ ∞ (fun q ↦ Real.exp (-wilson S a 2 q)) := (wilson_smooth S a 2).neg.exp
  exact (profile_integral_smooth (extendedWeight_smooth S a b c) hr).div
    ((box_smooth hz hr).comp contDiff_snd) fun _ ↦
      (boxPartition_pos (by linarith : -R < R)
        (smooth_slice (wilson_smooth S a 2) _).continuous).ne'

theorem relativeWeight_pos {R κ : ℝ} (hr : 0 < R) (hb : (30 * R + 1) ^ 2 ≤ κ)
    (t : ℝ) :
    0 < relativeWeight S a b c R (stepSize κ, t) := by
  obtain ⟨_, hτ, hu⟩ := size_small hr hb
  simp only [relativeWeight, extendedWeight_eq S a b c hτ.ne']
  refine div_pos ?_ (boxPartition_pos (by linarith : -R < R)
    (smooth_slice (wilson_smooth S a 2) _).continuous)
  refine boxIterIntegral_pos_of_continuous_pos
    (by linarith : -R < R) _ (exactWeight_cont S a b c _ _) fun x hx ↦ ?_
  exact mul_pos (Real.exp_pos _) (density_pos S hr hτ hu hx)

theorem relativeWeight_log {κ : ℝ} (hκ : 0 < κ) (R t : ℝ) :
    Real.log (relativeWeight S a b c R (stepSize κ, t)) = -freeEnergy S a b c R κ t := by
  have hp : stepSize κ ≠ 0 := by unfold stepSize; positivity
  simp only [relativeWeight, freeEnergy, extendedWeight_eq S a b c hp, neg_neg]

def compensated (R : ℝ) (p : ℝ × ℝ) :=
  relativeWeight S a b c R p * Real.exp (-(p.1 ^ 2 * blockCoefficient S a b c R p.2))

theorem compensated_smooth {R : ℝ} (hr : 0 < R) :
    ContDiff ℝ ∞ (compensated S a b c R) := by
  have h : ContDiff ℝ ∞ (blockCoefficient S a b c R) :=
    connected_smooth hr (wilson_smooth S a 2) (odd_smooth S a b c) (even_smooth S a b c)
  exact (relativeWeight_smooth S a b c hr).mul
    ((contDiff_fst.pow 2).mul (h.comp contDiff_snd)).neg.exp

theorem compensated_pos {R κ : ℝ} (hr : 0 < R) (hb : (30 * R + 1) ^ 2 ≤ κ) (t : ℝ) :
    0 < compensated S a b c R (stepSize κ, t) :=
  mul_pos (relativeWeight_pos S a b c hr hb t) (Real.exp_pos _)

theorem compensated_log {R κ : ℝ} (hr : 0 < R) (hb : (30 * R + 1) ^ 2 ≤ κ) (t : ℝ) :
    Real.log (compensated S a b c R (stepSize κ, t)) =
      -(freeEnergy S a b c R κ t + blockCoefficient S a b c R t / κ) := by
  have hk := (size_small hr hb).1
  rw [compensated, Real.log_mul (relativeWeight_pos S a b c hr hb t).ne'
    (Real.exp_pos _).ne', relativeWeight_log S a b c hk, Real.log_exp, size_sq hk]
  ring

end SmoothRatio

/-! ## A smooth logarithm outside the integration range

This auxiliary function is exactly the real logarithm for arguments
at least one half. The compensated integral is in that range uniformly
in the background for all sufficiently large couplings.
-/

def smoothLog (x : ℝ) :=
  1 / 2 * Real.log (x ^ 2 + Real.smoothTransition (1 - 2 * x))

theorem smoothLog_smooth : ContDiff ℝ ∞ smoothLog := by
  have hp (x : ℝ) : 0 < x ^ 2 + Real.smoothTransition (1 - 2 * x) := by
    by_cases h : x = 0
    · simp [h, Real.smoothTransition.one]
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (Real.smoothTransition.nonneg _)
  have hc : ContDiff ℝ ∞ (fun x : ℝ ↦ 1 - 2 * x) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (((contDiff_id.pow 2).add
    (Real.smoothTransition.contDiff.comp hc)).log (fun x ↦ (hp x).ne'))

theorem smoothLog_eq {x : ℝ} (hx : 1 / 2 ≤ x) : smoothLog x = Real.log x := by
  rw [smoothLog, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, Real.log_pow]
  push_cast
  ring

theorem stepSize_limit : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop

/-! ## Factoring the joint remainder before taking derivatives -/

theorem smooth_factor {f : ℝ × ℝ → ℝ} {D K : ℝ} {n : ℕ}
    (hf : ContDiff ℝ ∞ f) (hk : 0 < K)
    (hb : ∀ κ, K ≤ κ → ∀ t : ℝ, |t| ≤ 1 → |f (stepSize κ, t)| ≤ D * stepSize κ ^ n) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ r t : ℝ, |t| ≤ 1 → f (r, t) = r ^ n * g (r, t) := by
  induction n generalizing f with
  | zero => exact ⟨f, hf, fun _ _ _ ↦ by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    have hz (t : ℝ) (ht : |t| ≤ 1) : f (0, t) = 0 := by
      have hc : Continuous (fun r ↦ |f (r, t)|) :=
        (hf.continuous.comp (continuous_id.prodMk continuous_const)).abs
      have hd : Continuous (fun r : ℝ ↦ D * r ^ (n + 1)) :=
        continuous_const.mul (continuous_id.pow _)
      have h := le_of_tendsto_of_tendsto
        ((hc.tendsto 0).comp stepSize_limit) ((hd.tendsto 0).comp stepSize_limit)
        (eventually_atTop.2 ⟨K, fun κ hκ ↦ hb κ hκ t ht⟩)
      simpa using h
    have hs (κ : ℝ) (hκ : K ≤ κ) (t : ℝ) (ht : |t| ≤ 1) :
        |slopeAtZero f (stepSize κ, t)| ≤ D * stepSize κ ^ n := by
      have hr := hb κ hκ t ht
      have hp := hk.trans_le hκ
      let r := stepSize κ
      have hp' : 0 < r := by unfold r stepSize; positivity
      apply le_of_mul_le_mul_left _ hp'
      calc
        r * |slopeAtZero f (r, t)| = |r * slopeAtZero f (r, t)| := by
          rw [abs_mul, abs_of_pos hp']
        _ = |f (r, t)| := by rw [slope_formula hf, hz t ht, sub_zero]
        _ ≤ D * r ^ (n + 1) := hr
        _ = _ := by ring
    obtain ⟨g, hg, he⟩ := ih (slope_smooth hf) hs
    refine ⟨g, hg, fun r t ht ↦ ?_⟩
    have h := slope_formula hf r t
    rw [hz t ht, sub_zero, he r t ht] at h
    rw [← h, pow_succ]
    ring

section Flatness

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ) (c : ℝ)

theorem compensated_estimate {R : ℝ} (hr : 0 < R) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 < K ∧ ∀ κ, K ≤ κ → ∀ t, |t| ≤ 1 →
      1 / 2 ≤ compensated S a b c R (stepSize κ, t) ∧
      |Real.log (compensated S a b c R (stepSize κ, t))| ≤ D * stepSize κ ^ 4 ∧
      Real.log (compensated S a b c R (stepSize κ, t)) =
        -(freeEnergy S a b c R κ t + blockCoefficient S a b c R t / κ) := by
  obtain ⟨D, K, hd, hk, h⟩ := freeEnergy_exact_coefficient S a b c hr
  refine ⟨D, max K (max ((30 * R + 1) ^ 2) (2 * D + 1)), hd,
    lt_max_of_lt_left hk, fun κ hb t ht ↦ ?_⟩
  have hK := le_of_max_le_left hb
  have hκ := hk.trans_le hK
  have hR := le_of_max_le_left (le_of_max_le_right hb)
  have hD := le_of_max_le_right (le_of_max_le_right hb)
  have hl := compensated_log S a b c hr hR t
  have ha : |Real.log (compensated S a b c R (stepSize κ, t))| ≤ D / κ ^ 2 := by
    rw [hl, abs_neg]
    exact h κ hK t ht
  refine ⟨?_, by rw [size_four hκ, ← div_eq_mul_inv]; exact ha, hl⟩
  have hm : D / κ ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (κ - 1)]
  have h₀ := (abs_le.mp (ha.trans hm)).1
  have hp := Real.add_one_le_exp (Real.log (compensated S a b c R (stepSize κ, t)))
  rw [Real.exp_log (compensated_pos S a b c hr hR t)] at hp
  linarith only [h₀, hp]

theorem freeEnergy_smooth_remainder {R : ℝ} (hr : 0 < R) :
    ∃ (K : ℝ) (g : ℝ × ℝ → ℝ), 0 < K ∧ ContDiff ℝ ∞ g ∧
      ∀ κ, K ≤ κ → ∀ t, |t| ≤ 1 →
        freeEnergy S a b c R κ t =
          -κ⁻¹ * blockCoefficient S a b c R t + (κ ^ 2)⁻¹ * g (stepSize κ, t) := by
  obtain ⟨D, K, _, hk, h⟩ := compensated_estimate S a b c hr
  let f : ℝ × ℝ → ℝ := fun p ↦ -smoothLog (compensated S a b c R p)
  have hf : ContDiff ℝ ∞ f := (smoothLog_smooth.comp (compensated_smooth S a b c hr)).neg
  have hb (κ : ℝ) (hκ : K ≤ κ) (t : ℝ) (ht : |t| ≤ 1) :
      |f (stepSize κ, t)| ≤ D * stepSize κ ^ 4 := by
    unfold f
    rw [abs_neg, smoothLog_eq (h κ hκ t ht).1]
    exact (h κ hκ t ht).2.1
  obtain ⟨g, hg, he⟩ := smooth_factor hf hk hb
  refine ⟨K, g, hk, hg, fun κ hκ t ht ↦ ?_⟩
  have hh := he (stepSize κ) t ht
  unfold f at hh
  rw [smoothLog_eq (h κ hκ t ht).1, (h κ hκ t ht).2.2, neg_neg, size_four (hk.trans_le hκ)] at hh
  rw [← hh]
  ring

theorem remainder_derivative {F : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {K δ : ℝ}
    (hk : 0 < K) (hg : ContDiff ℝ ∞ g) (hs : ContDiff ℝ ∞ C)
    (he : ∀ κ, K ≤ κ → ∀ t, |t| ≤ δ →
      F κ t = -κ⁻¹ * C t + (κ ^ 2)⁻¹ * g (stepSize κ, t)) (n : ℕ) :
    ∃ D L : ℝ, 0 ≤ D ∧ 0 < L ∧
      ∀ κ : ℝ, L ≤ κ → ∀ t : ℝ, |t| < δ →
      |iteratedDeriv n (F κ) t + iteratedDeriv n C t / κ| ≤ D / κ ^ 2 := by
  have hp : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ g (p.2, p.1)) :=
    hg.comp (contDiff_snd.prodMk contDiff_fst)
  have hc := (isCompact_Icc (a := -δ) (b := δ)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨M, hm⟩ := hc.exists_bound_of_continuousOn
    (partialD_smooth hp n).continuous.continuousOn
  refine ⟨|M|, max K 1, abs_nonneg _, lt_max_of_lt_left hk, fun κ hb t ht ↦ ?_⟩
  have hK := le_of_max_le_left hb
  have hκ := hk.trans_le hK
  have hr₀ : stepSize κ ∈ Set.Icc (0 : ℝ) 1 := by
    unfold stepSize
    exact ⟨by positivity, inv_le_one_of_one_le₀
      (Real.le_sqrt_of_sq_le (by simpa using le_of_max_le_right hb))⟩
  have hv : |iteratedDeriv n (fun s ↦ g (stepSize κ, s)) t| ≤ |M| :=
    (hm (t, stepSize κ) ⟨abs_le.mp ht.le, hr₀⟩).trans (le_abs_self _)
  have hfg : F κ =ᶠ[𝓝 t] fun s ↦
      -κ⁻¹ * C s + (κ ^ 2)⁻¹ * g (stepSize κ, s) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2] with s hs
    exact he κ hK s (abs_lt.mpr hs).le
  have hc₁ : ContDiff ℝ ∞ (fun s ↦ -κ⁻¹ * C s) :=
    contDiff_const.mul hs
  have hc₂ : ContDiff ℝ ∞ (fun s ↦ (κ ^ 2)⁻¹ * g (stepSize κ, s)) :=
    contDiff_const.mul (hg.comp (contDiff_const.prodMk contDiff_id))
  rw [hfg.iteratedDeriv_eq n, iteratedDeriv_fun_add (contDiff_infty.mp hc₁ n).contDiffAt
    (contDiff_infty.mp hc₂ n).contDiffAt, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field]
  have hi (a b : ℝ) : -κ⁻¹ * a + (κ ^ 2)⁻¹ * b + a / κ = b / κ ^ 2 := by ring
  rw [hi, abs_div, abs_of_pos (by positivity : 0 < κ ^ 2)]
  exact div_le_div_of_nonneg_right hv (by positivity)

theorem freeEnergy_derivative {R : ℝ} (hr : 0 < R) (n : ℕ) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 < K ∧
      ∀ κ : ℝ, K ≤ κ → ∀ t : ℝ, |t| < 1 →
      |iteratedDeriv n (freeEnergy S a b c R κ) t +
        iteratedDeriv n (blockCoefficient S a b c R) t / κ| ≤ D / κ ^ 2 := by
  obtain ⟨K, g, hk, hg, he⟩ := freeEnergy_smooth_remainder S a b c hr
  exact remainder_derivative hk hg
    (connected_smooth hr (wilson_smooth S a 2) (odd_smooth S a b c) (even_smooth S a b c)) he n

theorem curvature_response {R : ℝ} (hr : 0 < R) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 < K ∧ ∀ κ : ℝ, K ≤ κ →
      |iteratedDeriv 2 (freeEnergy S a b c R κ) 0 +
        blockCurvature S a b c R / κ| ≤ D / κ ^ 2 := by
  obtain ⟨D, K, hd, hk, h⟩ := freeEnergy_derivative S a b c hr 2
  refine ⟨D, K, hd, hk, fun κ hκ ↦ ?_⟩
  rw [← block_curvature_eq S a b c hr]
  exact h κ hκ 0 (by norm_num)

end Flatness

/-! ## A kernel whose sharpness grows with the coupling

The radial normalizer cannot be treated as a smooth function of the
unscaled sharpness at infinity. The Riccati equation for its logarithmic
derivative does, however, have a smooth pullback under the change
`t = 1 / x²`. To prove this, extract one asymptotic coefficient at a time.
A damped differential equation with bounded forcing stays in the same
class after each extraction.
-/

section Damping

theorem damped_upper {g u : ℝ → ℝ} {C : ℝ} (h₀ : g 1 ≤ C)
    (hd : ∀ t, 1 ≤ t → HasDerivAt g (-4 * g t + u t) t)
    (hb : ∀ t, 1 ≤ t → u t ≤ 4 * C) :
    ∀ t, 1 ≤ t → g t ≤ C := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (4 * t) * (g t - C)
  have hw (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt w (Real.exp (4 * t) * (u t - 4 * C)) t := by
    refine ((((hasDerivAt_id' t).const_mul 4).exp).mul
      ((hd t ht).sub_const C)).congr_deriv ?_
    ring
  have hm : AntitoneOn w (Set.Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hw t (interior_subset ht)).hasDerivWithinAt) ?_
    exact fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hb t (interior_subset ht)))
  intro t ht
  have h : w t ≤ 0 :=
    (hm Set.self_mem_Ici ht ht).trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h₀))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (Real.exp_pos _))

theorem damped_bound {g u : ℝ → ℝ} {M : ℝ}
    (hd : ∀ t, 1 ≤ t → HasDerivAt g (-4 * g t + u t) t)
    (hb : ∀ t, 1 ≤ t → |u t| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 1 ≤ t → |g t| ≤ C := by
  let C := |g 1| + |M|
  have hc : 0 ≤ C := by unfold C; positivity
  have ha : |g 1| ≤ C := le_add_of_nonneg_right (abs_nonneg _)
  have hm : M ≤ 4 * C := by
    have h : M ≤ C := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    linarith
  have hp := damped_upper (abs_le.mp ha).2 hd (fun t ht ↦ (abs_le.mp (hb t ht)).2.trans hm)
  have hn (t : ℝ) (ht : 1 ≤ t) : HasDerivAt (fun x ↦ -g x) (-4 * -g t + -u t) t := by
    exact (hd t ht).neg.congr_deriv (by ring)
  have hq := damped_upper (g := fun x ↦ -g x) (u := fun x ↦ -u x)
    (neg_le.mp (abs_le.mp ha).1) hn fun t ht ↦ by linarith only [(abs_le.mp (hb t ht)).1, hm]
  exact ⟨C, hc, fun t ht ↦ abs_le.mpr ⟨neg_le.mp (hq t ht), hp t ht⟩⟩

structure Damped (f : ℝ → ℝ) (a : ℝ) (P : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 1 ≤ t → |f t| ≤ C
  differential : ∀ t, 0 < t →
    HasDerivAt f (-4 * (f t - a) + t⁻¹ * P (t⁻¹, f t)) t

def liftTerm (f : ℝ → ℝ) (a t : ℝ) := t * (f t - a)

def liftSource (P : ℝ × ℝ → ℝ) (a : ℝ) (p : ℝ × ℝ) := P (p.1, a + p.1 * p.2)

def nextSource (P : ℝ × ℝ → ℝ) (a : ℝ) (p : ℝ × ℝ) := p.2 + slopeAtZero (liftSource P a) p

def pull (f : ℝ → ℝ) (a x : ℝ) := if x = 0 then a else f ((x ^ 2)⁻¹)

variable {f : ℝ → ℝ} {a : ℝ} {P : ℝ × ℝ → ℝ}

theorem liftSource_smooth (h : ContDiff ℝ ∞ P) (a : ℝ) :
    ContDiff ℝ ∞ (liftSource P a) :=
  h.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_fst.mul contDiff_snd)))

theorem liftSource_identity (h : ContDiff ℝ ∞ P) (a x y : ℝ) :
    x * slopeAtZero (liftSource P a) (x, y) = P (x, a + x * y) - P (0, a) := by
  simpa only [liftSource, zero_mul, add_zero] using slope_formula (liftSource_smooth h a) x y

theorem liftTerm_back {t : ℝ} (ht : t ≠ 0) :
    t⁻¹ * liftTerm f a t = f t - a := by
  rw [liftTerm, inv_mul_cancel_left₀ ht]

theorem Damped.lift_deriv (h : Damped f a P) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (liftTerm f a)
      (-4 * liftTerm f a t + (f t - a + P (t⁻¹, f t))) t := by
  refine ((hasDerivAt_id' t).mul ((h.differential t ht).sub_const a)).congr_deriv ?_
  unfold liftTerm
  field_simp
  ring

theorem Damped.lift (h : Damped f a P) :
    Damped (liftTerm f a) (P (0, a) / 4) (nextSource P a) := by
  refine ⟨contDiff_snd.add (slope_smooth (liftSource_smooth h.smooth a)), ?_, ?_⟩
  · obtain ⟨C, _, hc⟩ := h.bounded
    have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -C) (b := C))
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn h.smooth.continuous.continuousOn
    refine damped_bound (u := fun t ↦ f t - a + P (t⁻¹, f t)) (M := C + |a| + B)
      (fun t ht ↦ h.lift_deriv (zero_lt_one.trans_le ht)) fun t ht ↦ ?_
    have hp : 0 < t := zero_lt_one.trans_le ht
    have hb : |P (t⁻¹, f t)| ≤ B :=
      hB (t⁻¹, f t) ⟨⟨by positivity, inv_le_one_of_one_le₀ ht⟩, abs_le.mp (hc t ht)⟩
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add_left (hc t ht) _)) hb)
  · intro t ht
    refine (h.lift_deriv ht).congr_deriv ?_
    rw [nextSource, mul_add, liftTerm_back ht.ne', liftSource_identity h.smooth,
      liftTerm_back ht.ne', show a + (f t - a) = f t by ring]
    ring

theorem pull_zero (f : ℝ → ℝ) (a : ℝ) : pull f a 0 = a := ite_eq_left rfl

theorem pull_ne {x : ℝ} (hx : x ≠ 0) : pull f a x = f ((x ^ 2)⁻¹) := ite_eq_right hx

theorem pull_factor (f : ℝ → ℝ) (a x : ℝ) :
    pull f a x = a + x ^ 2 * pull (liftTerm f a) (P (0, a) / 4) x := by
  by_cases hx : x = 0
  · simp [hx, pull_zero]
  rw [pull_ne hx, pull_ne hx, liftTerm, mul_inv_cancel_left₀ (pow_ne_zero _ hx)]
  ring

theorem pull_neg (f : ℝ → ℝ) (a x : ℝ) : pull f a (-x) = pull f a x := by
  simp [pull]

theorem Damped.deriv_away (h : Damped f a P) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (pull f a)
      (2 * x * (4 * pull (liftTerm (liftTerm f a) (P (0, a) / 4))
          (nextSource P a (0, P (0, a) / 4) / 4) x -
        slopeAtZero (liftSource P a) (x ^ 2, pull (liftTerm f a) (P (0, a) / 4) x))) x := by
  have he : pull f a =ᶠ[𝓝 x] fun y ↦ f ((y ^ 2)⁻¹) :=
    (eventually_ne_nhds hx).mono fun _ hy ↦ pull_ne hy
  have hd : HasDerivAt (fun y : ℝ ↦ (y ^ 2)⁻¹) (-2 * x / (x ^ 2) ^ 2) x := by
    refine (((hasDerivAt_id' x).pow 2).inv (pow_ne_zero _ hx)).congr_deriv ?_
    norm_num
  refine ((h.differential ((x ^ 2)⁻¹) (by positivity)).comp x hd).congr_deriv
    ?_ |>.congr_of_eventuallyEq he
  rw [inv_inv, ← pull_ne (f := f) (a := a) hx, pull_factor (P := P) f a x]
  have hh := liftSource_identity h.smooth a (x ^ 2) (pull (liftTerm f a) (P (0, a) / 4) x)
  rw [eq_add_of_sub_eq hh.symm]
  rw [pull_factor (P := nextSource P a) (liftTerm f a) (P (0, a) / 4) x]
  field_simp
  ring

theorem Damped.deriv_zero (h : Damped f a P) : HasDerivAt (pull f a) 0 0 := by
  obtain ⟨C, _, hc⟩ := h.lift.bounded
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hl : Tendsto (fun x : ℝ ↦ |x| * C) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hh : Continuous (fun x : ℝ ↦ |x| * C) := continuous_id.abs.mul continuous_const
    simpa using (hh.continuousWithinAt (x := 0) (s := {(0 : ℝ)}ᶜ)).tendsto
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)] with x hx hi
  have hx' : x ≠ 0 := hx
  have hu : 1 ≤ (x ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).mpr
    (by simpa using sq_le_sq' hi.1.le hi.2.le)
  rw [Real.norm_eq_abs, smul_eq_mul, zero_add, pull_zero, pull_ne hx',
    show x⁻¹ * (f ((x ^ 2)⁻¹) - a) = x * liftTerm f a ((x ^ 2)⁻¹) by
      unfold liftTerm; field_simp, abs_mul]
  exact mul_le_mul_of_nonneg_left (hc _ hu) (abs_nonneg _)

def pullDerivative (f : ℝ → ℝ) (a : ℝ) (P : ℝ × ℝ → ℝ) (x : ℝ) :=
  2 * x * (4 * pull (liftTerm (liftTerm f a) (P (0, a) / 4))
          (nextSource P a (0, P (0, a) / 4) / 4) x -
        slopeAtZero (liftSource P a) (x ^ 2, pull (liftTerm f a) (P (0, a) / 4) x))

theorem Damped.pull_deriv (h : Damped f a P) (x : ℝ) :
    HasDerivAt (pull f a) (pullDerivative f a P x) x := by
  by_cases hx : x = 0
  · subst x
    simpa only [pullDerivative, mul_zero, zero_mul] using h.deriv_zero
  · exact h.deriv_away hx

theorem Damped.pull_smooth (h : Damped f a P) : ContDiff ℝ ∞ (pull f a) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f a P with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦ (h.pull_deriv x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (h.pull_deriv x).differentiableAt, by simp, ?_⟩
    rw [show deriv (pull f a) = pullDerivative f a P from
      funext fun x ↦ (h.pull_deriv x).deriv]
    have hs := slope_smooth (liftSource_smooth h.smooth a)
    exact (contDiff_const.mul contDiff_id).mul
      ((contDiff_const.mul (ih h.lift.lift)).sub
        ((contDiff_infty.mp hs n).comp ((contDiff_id.pow 2).prodMk (ih h.lift))))

end Damping

/-! ## The exact character mean at inverse-square sharpness -/

open Aperanton.SU2HaarBesselEnclosure4D (su2CharRatio1 hasDerivAt_su2WeylI0
  hasDerivAt_su2WeylI1 su2WeylI0_pos_and_ratio_lt_one)
open Aperanton.WilsonAngularVariance4D (susceptibility susceptibility_identity)
open Aperanton.WilsonStapleRadialResponse4D (residual residual_range)
open Aperanton.SU2StapledNormalizer4D (peak peak_deriv)

theorem character_deriv (x : ℝ) : HasDerivAt su2CharRatio1 (susceptibility x) x := by
  refine ((hasDerivAt_su2WeylI1 x).div (hasDerivAt_su2WeylI0 x)
    (su2WeylI0_pos_and_ratio_lt_one x).1.ne').congr_deriv ?_
  unfold susceptibility
  ring

def radialSource (p : ℝ × ℝ) := 3 / 4 + p.2 - p.2 ^ 2

theorem radial_damped : Damped residual 0 radialSource := by
  refine ⟨(contDiff_const.add contDiff_snd).sub (contDiff_snd.pow 2),
    ⟨3 / 2, by norm_num, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hh := residual_range (zero_le_one.trans ht)
    exact (abs_of_nonneg hh.1).trans_le hh.2
  have hc : HasDerivAt (fun t ↦ su2CharRatio1 (2 * t))
      (susceptibility (2 * t) * (2 * 1)) t :=
    (character_deriv _).comp t ((hasDerivAt_id' t).const_mul 2)
  refine (((hasDerivAt_id' t).mul ((hc.const_mul 2).const_sub 2)).const_sub (3 / 2)).congr_deriv ?_
  have hh := susceptibility_identity t
  unfold radialSource
  rw [sub_zero, ← mul_right_inj' ht.ne']
  have he : t * (2 - 2 * su2CharRatio1 (2 * t)) = 3 / 2 - residual t := by
    unfold WilsonStapleRadialResponse4D.residual
    ring
  rw [mul_add t (-4 * residual t), mul_inv_cancel_left₀ ht.ne']
  linear_combination hh - he

def radialPull := pull residual 0
def radialLead := pull (liftTerm residual 0) (radialSource (0, 0) / 4)

theorem radialPull_smooth : ContDiff ℝ ∞ radialPull := radial_damped.pull_smooth

theorem radialLead_smooth : ContDiff ℝ ∞ radialLead := radial_damped.lift.pull_smooth

theorem radialLead_zero : radialLead 0 = 3 / 16 := by
  rw [radialLead, pull_zero, radialSource]
  norm_num

theorem radialPull_exact (x : ℝ) : radialPull x = x ^ 2 * radialLead x := by
  rw [radialPull, pull_factor (P := radialSource), zero_add, radialLead]

theorem radialPull_at_infinity {x : ℝ} (hx : x ≠ 0) :
    residual ((x ^ 2)⁻¹) = x ^ 2 * radialLead x :=
  (pull_ne (f := residual) (a := 0) hx).symm.trans (radialPull_exact x)

/-- Positive continuation of the identity on [1/2,∞). -/
def safe (x : ℝ) := x + (1 - x) * Real.smoothTransition (2 - 4 * x)

theorem safe_smooth : ContDiff ℝ ∞ safe :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))

theorem safe_eq {x : ℝ} (hx : 1 / 2 ≤ x) : safe x = x := by
  rw [safe, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem safe_pos (x : ℝ) : 0 < safe x := by
  rcases le_or_gt x (1 / 4) with h | h
  · rw [safe, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    linarith
  rcases le_or_gt (1 / 2) x with h' | h'
  · rw [safe_eq h']
    linarith
  exact add_pos_of_pos_of_nonneg (by linarith : 0 < x)
    (mul_nonneg (by linarith : 0 ≤ 1 - x) (Real.smoothTransition.nonneg _))

def segment (r s : ℝ) := 1 + s * (r - 1)

theorem segment_lower {r s : ℝ} (hr : 1 / 2 ≤ r) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ segment r s := by
  unfold segment
  nlinarith [hs.1, hs.2]

def radialTerm (α : ℝ) (p : ℝ × ℝ) :=
  -radialLead (p.1 / Real.sqrt (α * safe p.2)) / (α * safe p.2 ^ 2)

def radialCorrection (α : ℝ) (p : ℝ × ℝ) :=
  (p.2 - 1) * ∫ s in (0 : ℝ)..1, radialTerm α (p.1, segment p.2 s)

theorem radialTerm_smooth {α : ℝ} (ha : 0 < α) : ContDiff ℝ ∞ (radialTerm α) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ safe p.2) := safe_smooth.comp contDiff_snd
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sqrt (α * safe p.2)) :=
    ((contDiff_const (c := α)).mul hs).sqrt fun p ↦ (mul_pos ha (safe_pos p.2)).ne'
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (α * safe p.2)) :=
    contDiff_fst.div hx fun p ↦ (Real.sqrt_pos.mpr (mul_pos ha (safe_pos p.2))).ne'
  exact (radialLead_smooth.comp hu).neg.div (contDiff_const.mul (hs.pow 2))
    (fun p ↦ (mul_pos ha (sq_pos_of_pos (safe_pos p.2))).ne')

theorem radialCorrection_smooth {α : ℝ} (ha : 0 < α) :
    ContDiff ℝ ∞ (radialCorrection α) := by
  have he : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦
      radialTerm α (p.1.1, segment p.1.2 p.2)) :=
    (radialTerm_smooth ha).comp (contDiff_fst.fst.prodMk
      (contDiff_const.add (contDiff_snd.mul (contDiff_fst.snd.sub contDiff_const))))
  exact (contDiff_snd.sub contDiff_const).mul (unit_interval_smooth he)

theorem radialCorrection_even (α τ r : ℝ) :
    radialCorrection α (-τ, r) = radialCorrection α (τ, r) := by
  simp only [radialCorrection, radialTerm, neg_div, radialLead, pull_neg]

theorem radialTerm_zero (α : ℝ) {r : ℝ} (hr : 1 / 2 ≤ r) :
    radialTerm α (0, r) = -(3 / 16) / (α * r ^ 2) := by
  rw [radialTerm, safe_eq hr, zero_div, radialLead_zero]

theorem radialTerm_scaled {α κ r : ℝ} (ha : 0 < α) (hk : 0 < κ) (hr : 1 / 2 ≤ r) :
    stepSize κ ^ 2 * radialTerm α (stepSize κ, r) =
      -residual (α * κ * r) / r := by
  have hp : 0 < r := by linarith
  have hs : 0 < stepSize κ := by unfold stepSize; positivity
  have hx : 0 < stepSize κ / Real.sqrt (α * r) := by positivity
  have he : ((stepSize κ / Real.sqrt (α * r)) ^ 2)⁻¹ = α * κ * r := by
    rw [div_pow, size_sq hk, Real.sq_sqrt (by positivity)]
    field_simp
  have h := radialPull_at_infinity hx.ne'
  rw [he, div_pow, Real.sq_sqrt (by positivity)] at h
  rw [radialTerm, safe_eq hr, h]
  ring

theorem segment_integral {F f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ r, 1 / 2 ≤ r → HasDerivAt F (f r) r)
    {r : ℝ} (hr : 1 / 2 ≤ r) :
    (r - 1) * (∫ s in (0 : ℝ)..1, f (segment r s)) = F r - F 1 := by
  have hs (s : ℝ) : HasDerivAt (segment r) (r - 1) s := by
    exact (((hasDerivAt_id' s).mul_const (r - 1)).const_add 1).congr_deriv (one_mul _)
  have hp (s : ℝ) (h : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun y ↦ F (segment r y)) ((r - 1) * f (segment r s)) s := by
    rw [Set.uIcc_of_le zero_le_one] at h
    rw [mul_comm]
    exact (hd _ (segment_lower hr h)).comp s (hs s)
  have hm : Continuous (fun s ↦ (r - 1) * f (segment r s)) :=
    continuous_const.mul (hc.comp (continuous_iff_continuousAt.mpr
      fun s ↦ (hs s).continuousAt))
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hp
    (hm.intervalIntegrable _ _)]
  rw [segment, segment, one_mul, zero_mul, add_zero, show 1 + (r - 1) = r by ring]

theorem radialCorrection_zero {α r : ℝ} (ha : 0 < α) (hr : 1 / 2 ≤ r) :
    radialCorrection α (0, r) = 3 / (16 * α) * (1 / r - 1) := by
  let F : ℝ → ℝ := fun u ↦ 3 / (16 * α) * (1 / u)
  have hc : Continuous (fun u ↦ radialTerm α (0, u)) :=
    (radialTerm_smooth ha).continuous.comp (continuous_const.prodMk continuous_id)
  have hd (u : ℝ) (hu : 1 / 2 ≤ u) : HasDerivAt F (radialTerm α (0, u)) u := by
    have hp : 0 < u := by linarith
    rw [radialTerm_zero _ hu]
    have hu' := (hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id' u) hp.ne'
    refine (hu'.const_mul (3 / (16 * α))).congr_deriv ?_
    field_simp
    ring
  rw [radialCorrection, segment_integral hc hd hr]
  unfold F
  ring

theorem peak_slope {w u : ℝ} (hu : 1 / 2 ≤ u) :
    HasDerivAt (fun s ↦ peak (w * s) - 3 / 2 * Real.log s)
      (-residual (w * u) / u) u := by
  have hp : 0 < u := by linarith
  have h := (peak_deriv (w * u)).comp u ((hasDerivAt_id' u).const_mul w)
  refine (h.sub ((Real.hasDerivAt_log hp.ne').const_mul (3 / 2))).congr_deriv ?_
  unfold WilsonStapleRadialResponse4D.residual
  field_simp
  ring

theorem peak_exact {α κ r : ℝ} (ha : 0 < α) (hk : 0 < κ) (hr : 1 / 2 ≤ r) :
    peak (α * κ * r) - peak (α * κ) =
      3 / 2 * Real.log r + stepSize κ ^ 2 * radialCorrection α (stepSize κ, r) := by
  have hc : Continuous (fun u ↦ stepSize κ ^ 2 * radialTerm α (stepSize κ, u)) :=
    continuous_const.mul ((radialTerm_smooth ha).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hd (u : ℝ) (hu : 1 / 2 ≤ u) :
      HasDerivAt (fun s ↦ peak (α * κ * s) - 3 / 2 * Real.log s)
        (stepSize κ ^ 2 * radialTerm α (stepSize κ, u)) u := by
    rw [radialTerm_scaled ha hk hu]
    exact peak_slope hu
  have h := segment_integral hc hd hr
  rw [intervalIntegral.integral_const_mul, mul_one, Real.log_one] at h
  rw [radialCorrection]
  linarith only [h]

/-! ## The angular deficit and the radial factor on actual staples -/

open Aperanton.SU2StapledNormalizer4D (pathRadius radius_nonneg dispersion_eq
  normalizer_eq chi)
open Aperanton.SU2StapledNormalizer4D renaming dispersion → pathSpread
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
  (stapledPathDeficit stapledLinkAct_eq_mul_sub_deficit)

section ActualRadius

variable {N Nc : Fin 4 → ℕ}

theorem angular_deficit (U : Link4D N → SU2Group) (l : Link4D Nc) (v : SU2Group) :
    stapledPathDeficit su2FundRep U l v = 2 - stapledLinkAct chi 1 U l v := by
  unfold chi
  rw [stapledLinkAct_eq_mul_sub_deficit]
  push_cast
  ring

theorem radius_at_one (l : Link4D Nc) :
    pathRadius (1 : Link4D N → SU2Group) l = 1 := by
  let U := (1 : Link4D N → SU2Group)
  have hc : chi 1 = 2 := by
    change (Matrix.trace (1 : Square 2)).re = 2
    simp
  have hd : pathSpread U l = 0 := by
    simp only [pathSpread, angular_deficit, U, stapledLinkAct, stapledPathHolonomy_one,
      inv_one, mul_one, hc, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, card_faceOffsets4D, nsmul_eq_mul]
    norm_num [Nat.factorial]
  rw [dispersion_eq] at hd
  change pathRadius U l = 1
  nlinarith [radius_nonneg U l]

def smoothRadius (U : Link4D N → SU2Group) (l : Link4D Nc) :=
  Real.sqrt (safe (1 - pathSpread U l))

theorem smoothRadius_eq (U : Link4D N → SU2Group) (l : Link4D Nc)
    (h : 1 / 2 ≤ pathRadius U l ^ 2) :
    smoothRadius U l = pathRadius U l := by
  rw [smoothRadius, dispersion_eq, sub_sub_cancel, safe_eq h, Real.sqrt_sq (radius_nonneg U l)]

theorem smoothRadius_pos (U : Link4D N → SU2Group) (l : Link4D Nc) :
    0 < smoothRadius U l := Real.sqrt_pos.mpr (safe_pos _)

theorem linkAct_scale (U : Link4D N → SU2Group) (l : Link4D Nc) (v : SU2Group) (w : ℝ) :
    stapledLinkAct chi w U l v = w * stapledLinkAct chi 1 U l v := by
  rw [stapledLinkAct, stapledLinkAct]
  ring

theorem link_kernel_at_scale (U : Link4D N → SU2Group) (l : Link4D Nc) (v : SU2Group)
    {α κ : ℝ} (ha : 0 < α) (hk : 0 < κ) (hr : 1 / 2 ≤ pathRadius U l ^ 2) :
    let r := smoothRadius U l
    (-Real.log (stapledLinkKer SU2Group chi (α * κ) U l v)) =
      κ * (α * (2 * r - stapledLinkAct chi 1 U l v)) - peak (α * κ) -
        3 / 2 * Real.log r - stepSize κ ^ 2 * radialCorrection α (stepSize κ, r) := by
  intro r
  have he : 1 / 2 ≤ pathRadius U l := by nlinarith [radius_nonneg U l]
  have hp : 0 < pathRadius U l := by linarith
  have hz := stapledLinkNorm_pos SU2Group
    (continuous_charPlaq SU2Group su2FundRep) (α * κ) U l
  have hm : Real.log (stapledLinkNorm SU2Group chi (α * κ) U l) =
      2 * (α * κ * pathRadius U l) - peak (α * κ * pathRadius U l) := by
    rw [normalizer_eq U l hp, peak, sub_sub_cancel]
  change 0 < stapledLinkNorm SU2Group chi (α * κ) U l at hz
  rw [stapledLinkKer, Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp,
    hm, linkAct_scale U l v (α * κ)]
  dsimp only [r]
  rw [smoothRadius_eq U l hr]
  linarith only [peak_exact ha hk he]

theorem act_conj [∀ j, NeZero (Nc j)] (hN : ∀ i, N i = 2 * Nc i)
    (U : Link4D N → SU2Group) (l : Link4D Nc) (v g : SU2Group) :
    stapledLinkAct chi 1 (gaugeTransform4D (fun _ ↦ g) U) l (g * v * g⁻¹) =
      stapledLinkAct chi 1 U l v := by
  rw [stapledLinkAct, stapledLinkAct]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [stapledPathHolonomy_gaugeTransform hN]
  simp only [coarseGaugeOf]
  rw [show (g * stapledPathHolonomy U l η σ * g⁻¹)⁻¹ * (g * v * g⁻¹) =
      g * ((stapledPathHolonomy U l η σ)⁻¹ * v) * g⁻¹ by group]
  exact charPlaq_conj SU2Group su2FundRep _ _

theorem smoothRadius_conj [∀ j, NeZero (Nc j)] (hN : ∀ i, N i = 2 * Nc i)
    (U : Link4D N → SU2Group) (l : Link4D Nc) (g : SU2Group) :
    smoothRadius (gaugeTransform4D (fun _ ↦ g) U) l = smoothRadius U l := by
  simp only [smoothRadius, pathSpread, angular_deficit,
    stapledPathHolonomy_gaugeTransform hN, coarseGaugeOf, act_conj hN]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Link4D N → SU2Group} (h : ∀ e, SmoothGroup (fun p ↦ U p e))

include h in
theorem act_smooth (l : Link4D Nc) {V : E → SU2Group} (hv : SmoothGroup V) :
    ContDiff ℝ ∞ (fun p ↦ stapledLinkAct chi 1 (U p) l (V p)) := by
  simp only [source_act]
  exact smooth_trace (W := fun p ↦ sourceMatrix 1 (U p) l * (V p).1.1)
    ((source_smooth h (c := fun _ ↦ 1) contDiff_const l).mul hv)

include h in
theorem dispersion_smooth (l : Link4D Nc) :
    ContDiff ℝ ∞ (fun p ↦ pathSpread (U p) l) := by
  simp only [pathSpread, angular_deficit]
  refine contDiff_const.mul (ContDiff.sum fun η _ ↦ ContDiff.sum fun σ _ ↦ ?_)
  exact contDiff_const.sub (act_smooth h l (smooth_path h l η σ))

include h in
theorem radius_smooth (l : Link4D Nc) :
    ContDiff ℝ ∞ (fun p ↦ smoothRadius (U p) l) :=
  (safe_smooth.comp (contDiff_const.sub (dispersion_smooth h l))).sqrt
    (fun _ ↦ (safe_pos _).ne')

end ActualRadius

/-! ## One chart for all links in the finite integral -/

theorem uniform_profile_neighborhood {D : ℕ} (R : ℝ) {P : Set (Profile D)}
    (ho : IsOpen P) (h₀ : ∀ x, ((0 : ℝ), (0 : ℝ), x) ∈ P) :
    ∃ δ > 0, ∀ τ : ℝ, |τ| ≤ δ → ∀ t : ℝ, |t| ≤ δ →
      ∀ x : Point D, (∀ i, x i ∈ Set.Icc (-R) R) → (τ, t, x) ∈ P := by
  let B : (ℝ × ℝ) × Point D → Profile D := fun w ↦ (w.1.1, w.1.2, w.2)
  have hc : Continuous B := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hs : {(0 : ℝ × ℝ)} ×ˢ boxSet D (-R) R ⊆ B ⁻¹' P := by
    rintro ⟨p, x⟩ ⟨hp, _⟩
    change p = 0 at hp
    subst p
    exact h₀ x
  obtain ⟨u, v, hu, _, hu₀, hK, h⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_boxSet D (-R) R) (ho.preimage hc) hs
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hu₀ (Set.mem_singleton _)))
  refine ⟨δ / 2, by positivity, fun τ hτ t ht x hx ↦ ?_⟩
  have hp : (τ, t) ∈ u := hδ (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    exact max_lt (by linarith) (by linarith))
  exact h (show ((τ, t), x) ∈ u ×ˢ v from ⟨hp, hK (fun i _ ↦ hx i)⟩)

section Domain

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ)

theorem sample_flat (x : Point (dim S)) : sample S a (0, 0, x) = 1 := by
  funext e
  simp [sample, field, perturbed, motion_origin, angle, su2DiagRot_zero]

def regular (Nc : Fin 4 → ℕ) (p : Profile (dim S)) : Prop :=
  ∀ l : Link4D Nc, 1 / 2 ≤ pathRadius (sample S a p) l ^ 2

theorem regular_domain (Nc : Fin 4 → ℕ) [∀ j, NeZero (Nc j)] (R : ℝ) :
    ∃ δ > 0, ∀ τ : ℝ, |τ| ≤ δ → ∀ t : ℝ, |t| ≤ δ →
      ∀ x : Point (dim S), (∀ i, x i ∈ Set.Icc (-R) R) →
        regular S a Nc (τ, t, x) := by
  let P (l : Link4D Nc) := {p : Profile (dim S) | pathSpread (sample S a p) l < 1 / 2}
  have ho (l : Link4D Nc) : IsOpen (P l) :=
    isOpen_lt (dispersion_smooth (sample_smooth S a) l).continuous continuous_const
  have hz (x : Point (dim S)) : ((0 : ℝ), (0 : ℝ), x) ∈ ⋂ l, P l := by
    refine Set.mem_iInter.mpr fun l ↦ ?_
    change pathSpread (sample S a (0, 0, x)) l < 1 / 2
    rw [sample_flat, dispersion_eq, radius_at_one]
    norm_num
  obtain ⟨δ, hd, hδ⟩ := uniform_profile_neighborhood R (isOpen_iInter_of_finite ho) hz
  refine ⟨δ, hd, fun τ hτ t ht x hx l ↦ ?_⟩
  have h : pathSpread (sample S a (τ, t, x)) l < 1 / 2 :=
    Set.mem_iInter.mp (hδ τ hτ t ht x hx) l
  rw [dispersion_eq] at h
  linarith only [h]

theorem kernelEnergy_sum [∀ j, NeZero (Nc j)] (b : Link4D Nc → ℝ) (c : ℝ)
    (p : Profile (dim S)) :
    kernelEnergy S a b c p = ∑ l : Link4D Nc,
      -Real.log (stapledLinkKer SU2Group chi c (sample S a p) l (target b p.2.1 l)) := by
  rw [kernelEnergy, stapledBlockKer, Real.log_prod (fun l _ ↦
    (stapledLinkKer_pos SU2Group chi_cont c _ l _).ne'), Finset.sum_neg_distrib]

end Domain

/-! ## Exact separation at linear sharpness

Each link contributes a scaled angular action, a radial logarithm,
a smooth inverse-coupling correction and the same scalar peak.
All four terms are retained.
-/

section Sharp

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ) (α : ℝ)

def radius (p : Profile (dim S)) (l : Link4D Nc) := smoothRadius (sample S a p) l

def angularAction (p : Profile (dim S)) :=
  ∑ l : Link4D Nc, α * (2 * radius S a p l -
    stapledLinkAct chi 1 (sample S a p) l (target b p.2.1 l))

def radialAction (Nc : Fin 4 → ℕ) [∀ j, NeZero (Nc j)] (p : Profile (dim S)) :=
  ∑ l : Link4D Nc, -(3 / 2) * Real.log (radius S a p l)

def radialRemainder (Nc : Fin 4 → ℕ) [∀ j, NeZero (Nc j)] (α τ : ℝ)
    (p : Profile (dim S)) :=
  ∑ l : Link4D Nc, -radialCorrection α (τ, radius S a p l)

theorem kernelEnergy_separated {α κ : ℝ} (ha : 0 < α) (hk : 0 < κ)
    {p : Profile (dim S)} (hp : regular S a Nc p) :
    kernelEnergy S a b (α * κ) p =
      κ * angularAction S a b α p - Fintype.card (Link4D Nc) * peak (α * κ) +
      radialAction S a Nc p + stepSize κ ^ 2 * radialRemainder S a Nc α (stepSize κ) p := by
  rw [kernelEnergy_sum, angularAction, radialAction, radialRemainder, Finset.mul_sum,
    Finset.mul_sum, ← nsmul_eq_mul, ← card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [link_kernel_at_scale _ _ _ ha hk (hp l)]
  unfold radius
  ring

omit [∀ j, NeZero (Nc j)] in
theorem target_smooth (l : Link4D Nc) :
    SmoothGroup (fun p : Profile (dim S) ↦ target b p.2.1 l) :=
  smooth_diagonal ((contDiff_fst.comp contDiff_snd).mul contDiff_const)

theorem angular_smooth : ContDiff ℝ ∞ (angularAction S a b α) := by
  unfold angularAction
  refine ContDiff.sum fun l _ ↦ contDiff_const.mul ?_
  exact (contDiff_const.mul (radius_smooth (sample_smooth S a) l)).sub
    (act_smooth (sample_smooth S a) l (target_smooth S b l))

theorem radial_smooth : ContDiff ℝ ∞ (radialAction S a Nc) := by
  unfold radialAction
  refine ContDiff.sum fun l _ ↦ contDiff_const.mul ?_
  exact (radius_smooth (sample_smooth S a) l).log (fun _ ↦ (smoothRadius_pos _ _).ne')

theorem radialRemainder_smooth {α : ℝ} (ha : 0 < α)
    {u : Profile (dim S) → ℝ} (hu : ContDiff ℝ ∞ u)
    {v : Profile (dim S) → Profile (dim S)} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p ↦ radialRemainder S a Nc α (u p) (v p)) := by
  unfold radialRemainder
  refine ContDiff.sum fun l _ ↦ ?_
  exact ((radialCorrection_smooth ha).comp
    (hu.prodMk ((radius_smooth (sample_smooth S a) l).comp hv))).neg

theorem angular_reverse (t : ℝ) (x : Point (dim S)) (τ : ℝ) :
    angularAction S a b α (τ, t, -x) = angularAction S a b α (-τ, t, x) := by
  simp only [angularAction, radius, sample, field_reverse]

theorem radial_reverse (t : ℝ) (x : Point (dim S)) (τ : ℝ) :
    radialAction S a Nc (τ, t, -x) = radialAction S a Nc (-τ, t, x) := by
  simp only [radialAction, radius, sample, field_reverse]

theorem angular_mirror (hN : ∀ i, N i = 2 * Nc i) (t : ℝ) (x : Point (dim S)) (τ : ℝ) :
    angularAction S a b α (τ, -t, flip (flipIndex S) x) =
      angularAction S a b α (τ, t, x) := by
  simp only [angularAction, radius, sample, field_mirror, target, neg_mul, smoothRadius_conj hN]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Weyl_diagonal, act_conj hN]

theorem radial_mirror (hN : ∀ i, N i = 2 * Nc i) (t : ℝ) (x : Point (dim S)) (τ : ℝ) :
    radialAction S a Nc (τ, -t, flip (flipIndex S) x) = radialAction S a Nc (τ, t, x) := by
  simp only [radialAction, radius, sample, field_mirror, smoothRadius_conj hN]

def scaledWilson := actionProfile S a + angularAction S a b α

def radialChange (Nc : Fin 4 → ℕ) [∀ j, NeZero (Nc j)] (α : ℝ) (p : Profile (dim S)) :=
  radialRemainder S a Nc α p.1 p - radialRemainder S a Nc α p.1 (0, p.2)

theorem scaledWilson_smooth : ContDiff ℝ ∞ (scaledWilson S a b α) :=
  (sample_action_smooth S a).add (angular_smooth S a b α)

theorem radialChange_smooth {α : ℝ} (ha : 0 < α) :
    ContDiff ℝ ∞ (radialChange S a Nc α) :=
  (radialRemainder_smooth S a ha contDiff_fst contDiff_id).sub
    (radialRemainder_smooth S a ha contDiff_fst (contDiff_const.prodMk contDiff_snd))

theorem radialChange_zero (t : ℝ) (x : Point (dim S)) :
    radialChange S a Nc α (0, t, x) = 0 := sub_self _

theorem radialChange_reverse (t : ℝ) (x : Point (dim S)) (τ : ℝ) :
    radialChange S a Nc α (τ, t, -x) = radialChange S a Nc α (-τ, t, x) := by
  simp only [radialChange, radialRemainder, radius, sample, field_reverse, neg_zero,
    radialCorrection_even]

end Sharp

/-! ## Taylor coefficients of the scaled interaction -/

section Shift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem coefficient_zero (f : ℝ × E → ℝ) (x : E) : coefficient f 0 x = f (0, x) := by
  simp [coefficient]

theorem coefficient_slope_zero {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) :
    coefficient f 1 x = rate f (0, x) := by
  rw [coefficient, iteratedDeriv_one, (rate_deriv hf 0 x).deriv]
  simp

theorem coefficient_sum {f g : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : E) :
    coefficient (f + g) n x = coefficient f n x + coefficient g n x := by
  have h₁ : ContDiff ℝ ∞ (fun t ↦ f (t, x)) := hf.comp (contDiff_id.prodMk contDiff_const)
  have h₂ : ContDiff ℝ ∞ (fun t ↦ g (t, x)) := hg.comp (contDiff_id.prodMk contDiff_const)
  simp only [coefficient, Pi.add_apply]
  rw [iteratedDeriv_fun_add (contDiff_infty.mp h₁ n).contDiffAt
    (contDiff_infty.mp h₂ n).contDiffAt, add_div]

theorem coefficient_times_parameter {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    coefficient (fun p ↦ p.1 * f p) (n + 1) x = coefficient f n x := by
  have h₁ : ContDiffAt ℝ (↑(n + 1 : ℕ)) (fun t : ℝ ↦ t) 0 := contDiffAt_id
  have h₂ : ContDiff ℝ ∞ (fun t ↦ f (t, x)) := hf.comp (contDiff_id.prodMk contDiff_const)
  rw [coefficient, coefficient, iteratedDeriv_fun_mul h₁ (contDiff_infty.mp h₂ (n + 1)).contDiffAt,
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · rw [iteratedDeriv_fun_id_zero, ite_eq_left rfl, Nat.choose_one_right,
      Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_one]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem coefficient_translate {f : ℝ × E → ℝ} (g : E → ℝ) (n : ℕ) (x : E) :
    coefficient (fun p ↦ f p - g p.2) (n + 1) x = coefficient f (n + 1) x := by
  have he : (fun t ↦ f (t, x) - g x) = fun t ↦ -g x + f (t, x) := by
    funext t
    ring
  rw [coefficient, he, iteratedDeriv_const_add (Nat.succ_pos _), coefficient]

theorem coefficient_slope [FiniteDimensional ℝ E] {f : ℝ × E → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    coefficient (slopeAtZero f) n x = coefficient f (n + 1) x := by
  have he : (fun p : ℝ × E ↦ p.1 * slopeAtZero f p) =
      fun p ↦ f p - f (0, p.2) := funext fun p ↦ slope_formula hf p.1 p.2
  rw [← coefficient_times_parameter (slope_smooth hf), he]
  exact coefficient_translate (fun z ↦ f (0, z)) n x

end Shift

/-- Subtract the value and linear source of the leading action, the vacuum
of the unscaled term, and the vacuum of the inverse-coupling correction.
The last subtraction is already present in `C`. -/
def centeredProfile {D : ℕ} (A B C : Profile D → ℝ) : Profile D → ℝ :=
  slopeAtZero (slopeAtZero A) + (fun p ↦ B p - B (0, p.2)) + (fun p ↦ p.1 * (p.1 * C p))

section ProfileVertices

variable {D : ℕ} {A B C : Profile D → ℝ}

theorem vacuum_smooth (hb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun p : Profile D ↦ B p - B (0, p.2)) :=
  hb.sub (hb.comp (contDiff_const.prodMk contDiff_snd))

theorem centeredProfile_smooth (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (hc : ContDiff ℝ ∞ C) : ContDiff ℝ ∞ (centeredProfile A B C) :=
  ((slope_smooth (slope_smooth ha)).add (vacuum_smooth hb)).add
    (contDiff_fst.mul (contDiff_fst.mul hc))

theorem centeredProfile_zero (ha : ContDiff ℝ ∞ A) (B C : Profile D → ℝ)
    (p : ℝ × Point D) : coefficient (centeredProfile A B C) 0 p = coefficient A 2 p := by
  rw [← coefficient_slope ha 1, ← coefficient_slope (slope_smooth ha) 0]
  simp only [coefficient_zero, centeredProfile, Pi.add_apply, sub_self, zero_mul, add_zero]

theorem centeredProfile_one (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (hc : ContDiff ℝ ∞ C) (p : ℝ × Point D) :
    coefficient (centeredProfile A B C) 1 p = coefficient A 3 p + coefficient B 1 p := by
  have hd := slope_smooth (slope_smooth ha)
  have he : ContDiff ℝ ∞ (slopeAtZero (slopeAtZero A) + (fun q ↦ B q - B (0, q.2))) :=
    hd.add (vacuum_smooth hb)
  rw [centeredProfile, coefficient_sum he (contDiff_fst.mul (contDiff_fst.mul hc)),
    coefficient_sum hd (vacuum_smooth hb), coefficient_slope (slope_smooth ha),
    coefficient_slope ha, coefficient_translate (f := B) (fun y ↦ B (0, y)) 0,
    coefficient_times_parameter (contDiff_fst.mul hc) 0, coefficient_zero,
    zero_mul, add_zero]

theorem centeredProfile_two (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (hc : ContDiff ℝ ∞ C) (p : ℝ × Point D) (h₀ : C (0, p) = 0) :
    coefficient (centeredProfile A B C) 2 p = coefficient A 4 p + coefficient B 2 p := by
  have hd := slope_smooth (slope_smooth ha)
  have he : ContDiff ℝ ∞ (slopeAtZero (slopeAtZero A) + (fun q ↦ B q - B (0, q.2))) :=
    hd.add (vacuum_smooth hb)
  rw [centeredProfile, coefficient_sum he (contDiff_fst.mul (contDiff_fst.mul hc)),
    coefficient_sum hd (vacuum_smooth hb), coefficient_slope (slope_smooth ha),
    coefficient_slope ha, coefficient_translate (f := B) (fun y ↦ B (0, y)) 1,
    coefficient_times_parameter (contDiff_fst.mul hc) 1, coefficient_times_parameter hc 0,
    coefficient_zero, h₀, add_zero]

end ProfileVertices

/-! ## A smooth, integrated action at the origin

Compute the logarithmic derivative on each fluctuating slice. The
second derivative subtracts the variance in the same slice. This
also identifies the coefficient for additional smooth interactions.
-/

section Logarithm

variable {D : ℕ} {R : ℝ}

def logIntegral (R : ℝ) (E : Family D) (r : ℝ) :=
  -Real.log (boxIntegral R (fun p ↦ Real.exp (-E p)) r)

theorem exponential_rate {E : Family D} (he : ContDiff ℝ ∞ E) :
    rate (fun p ↦ Real.exp (-E p)) = fun p ↦ -(rate E p) * Real.exp (-E p) := by
  funext p
  have h := ((rate_deriv he p.1 p.2).neg.exp).unique (rate_deriv he.neg.exp p.1 p.2)
  simpa only [Prod.mk.eta, Pi.neg_apply, mul_comm] using h.symm

open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D (boxProbExpect_const_mul)

theorem logIntegral_deriv {E : Family D} (he : ContDiff ℝ ∞ E)
    (hr : 0 < R) (r : ℝ) :
    HasDerivAt (logIntegral R E) (mean R E (rate E) r) r := by
  have hz : 0 < boxIntegral R (fun p ↦ Real.exp (-E p)) r :=
    boxPartition_pos (by linarith : -R < R) (smooth_slice he r).continuous
  refine ((box_deriv he.neg.exp hr r).log hz.ne').neg.congr_deriv ?_
  rw [exponential_rate he]
  have hc : Continuous (fun x ↦ rate E (r, x) * Real.exp (-E (r, x))) :=
    (smooth_slice (rate_smooth he) r).continuous.mul (smooth_slice he.neg.exp r).continuous
  have hn : boxIntegral R (fun p ↦ -rate E p * Real.exp (-E p)) r =
      -boxIntegral R (fun p ↦ rate E p * Real.exp (-E p)) r := by
    unfold boxIntegral
    simp only [neg_mul]
    simpa only [neg_one_mul, Pi.mul_apply] using
      boxIterIntegral_const_mul_left D (-R) R (-1) hc
  rw [hn, neg_div, neg_neg]
  rfl

theorem logIntegral_second {E : Family D} (he : ContDiff ℝ ∞ E) (hr : 0 < R) (r : ℝ) :
    iteratedDeriv 2 (logIntegral R E) r = response R E (rate E) r := by
  have h : deriv (logIntegral R E) = mean R E (rate E) :=
    funext fun u ↦ (logIntegral_deriv he hr u).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h,
    (mean_deriv he (rate_smooth he) hr r).deriv]

def slice (E : Profile D → ℝ) (t : ℝ) : Family D := fun p ↦ E (p.1, t, p.2)

theorem profile_slice {E : Profile D → ℝ} (he : ContDiff ℝ ∞ E) (t : ℝ) :
    ContDiff ℝ ∞ (slice E t) :=
  he.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

def integrated (R : ℝ) (E : Profile D → ℝ) (p : ℝ × ℝ) :=
  logIntegral R (slice E p.2) p.1 - logIntegral R (slice E p.2) 0

theorem integrated_smooth {E : Profile D → ℝ} (he : ContDiff ℝ ∞ E)
    (hr : 0 < R) : ContDiff ℝ ∞ (integrated R E) := by
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ logIntegral R (slice E p.2) p.1) :=
    ((profile_integral_smooth he.neg.exp hr).log fun p ↦
      (boxPartition_pos (by linarith : -R < R)
        (smooth_slice (profile_slice he p.2) p.1).continuous).ne').neg
  exact hz.sub (hz.comp (contDiff_const.prodMk contDiff_snd))

theorem slice_coefficient {E : Profile D → ℝ} (he : ContDiff ℝ ∞ E)
    (t : ℝ) (x : Point D) :
    rate (slice E t) (0, x) = coefficient E 1 (t, x) := by
  rw [coefficient, iteratedDeriv_one]
  have h := (rate_deriv (profile_slice he t) 0 x).deriv
  simpa only [Nat.factorial_one, Nat.cast_one, div_one, slice] using h.symm

theorem slice_second {E : Profile D → ℝ} (he : ContDiff ℝ ∞ E)
    (t : ℝ) (x : Point D) :
    rate (rate (slice E t)) (0, x) = 2 * coefficient E 2 (t, x) := by
  have hs := profile_slice he t
  have hd : deriv (fun r ↦ slice E t (r, x)) = fun r ↦ rate (slice E t) (r, x) :=
    funext fun r ↦ (rate_deriv hs r x).deriv
  have h : iteratedDeriv 2 (fun r ↦ E (r, t, x)) 0 = rate (rate (slice E t)) (0, x) := by
    change iteratedDeriv (1 + 1) (fun r ↦ slice E t (r, x)) 0 = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd, (rate_deriv (rate_smooth hs) 0 x).deriv]
  rw [coefficient, h]
  norm_num [Nat.factorial]
  ring

theorem integrated_even {E : Profile D → ℝ}
    (he : ∀ r t x, E (r, t, -x) = E (-r, t, x)) (r t : ℝ) :
    integrated R E (-r, t) = integrated R E (r, t) := by
  have hw : (fun x ↦ Real.exp (-E (-r, t, x))) =
      (fun x ↦ Real.exp (-E (r, t, -x))) := by simp only [he]
  simp only [integrated, logIntegral, boxIntegral, slice, hw,
    boxIterIntegral_neg_symm D R (fun x ↦ Real.exp (-E (r, t, x)))]

theorem integrated_coefficient {E : Profile D → ℝ} (he : ContDiff ℝ ∞ E)
    (hr : 0 < R) (t : ℝ) :
    coefficient (integrated R E) 2 t =
      -connected R (coefficient E 0) (coefficient E 1) (coefficient E 2) t +
        1 / 2 * mean R (coefficient E 0) (coefficient E 1) t ^ 2 := by
  have hs := profile_slice he t
  have hh := (smooth_slice hs 0).continuous
  have h₂ := (smooth_slice (coefficient_smooth he 2) t).continuous
  have heq : (fun r ↦ integrated R E (r, t)) =
      fun r ↦ -logIntegral R (slice E t) 0 + logIntegral R (slice E t) r := by
    funext r
    rw [integrated]
    ring
  rw [coefficient, heq, iteratedDeriv_const_add (by decide : 0 < 2), logIntegral_second hs hr]
  have h₀ : mean R (slice E t) (rate (rate (slice E t))) 0 =
      2 * mean R (coefficient E 0) (coefficient E 2) t := by
    simp only [mean, coefficient_zero, slice_second he]
    exact boxProbExpect_const_mul hh h₂ 2
  have h₁ : mean R (slice E t) (rate (slice E t)) 0 =
      mean R (coefficient E 0) (coefficient E 1) t := by
    simp only [mean, coefficient_zero, slice_coefficient he]
    rfl
  have hsq : mean R (slice E t) (rate (slice E t) * rate (slice E t)) 0 =
      mean R (coefficient E 0) (fun p ↦ coefficient E 1 p ^ 2) t := by
    simp only [mean, coefficient_zero, Pi.mul_apply, slice_coefficient he, sq]
    rfl
  rw [response, h₀, h₁, hsq, connected]
  norm_num [Nat.factorial]
  ring

end Logarithm

section ExactExpansion

theorem fourth_order_identity {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ r t : ℝ, f (r, t) =
      f (0, t) + r * coefficient f 1 t + r ^ 2 * coefficient f 2 t +
        r ^ 3 * coefficient f 3 t + r ^ 4 * g (r, t) := by
  let f₁ := slopeAtZero f
  let f₂ := slopeAtZero f₁
  let f₃ := slopeAtZero f₂
  have h₁ : ContDiff ℝ ∞ f₁ := slope_smooth hf
  have h₂ : ContDiff ℝ ∞ f₂ := slope_smooth h₁
  have h₃ : ContDiff ℝ ∞ f₃ := slope_smooth h₂
  refine ⟨slopeAtZero f₃, slope_smooth h₃, fun r t ↦ ?_⟩
  have c₁ : f₁ (0, t) = coefficient f 1 t :=
    (coefficient_zero f₁ t).symm.trans (coefficient_slope hf 0 t)
  have c₂ : f₂ (0, t) = coefficient f 2 t :=
    (coefficient_zero f₂ t).symm.trans
      ((coefficient_slope h₁ 0 t).trans (coefficient_slope hf 1 t))
  have c₃ : f₃ (0, t) = coefficient f 3 t :=
    (coefficient_zero f₃ t).symm.trans ((coefficient_slope h₂ 0 t).trans
      ((coefficient_slope h₁ 1 t).trans (coefficient_slope hf 2 t)))
  have a₀ : r * f₁ (r, t) = f (r, t) - f (0, t) := slope_formula hf r t
  have a₁ : r * f₂ (r, t) = f₁ (r, t) - coefficient f 1 t := by
    rw [← c₁]
    exact slope_formula h₁ r t
  have a₂ : r * f₃ (r, t) = f₂ (r, t) - coefficient f 2 t := by
    rw [← c₂]
    exact slope_formula h₂ r t
  have a₃ := slope_formula h₃ r t
  rw [c₃] at a₃
  linear_combination -a₀ - r * a₁ - r ^ 2 * a₂ - r ^ 3 * a₃

variable {D : ℕ} {E : Profile D → ℝ} {R : ℝ}

theorem integrated_remainder (he : ContDiff ℝ ∞ E)
    (hp : ∀ r t x, E (r, t, -x) = E (-r, t, x)) (hr : 0 < R) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ r t : ℝ,
      integrated R E (r, t) =
        -r ^ 2 * connected R (coefficient E 0) (coefficient E 1) (coefficient E 2) t +
        r ^ 4 * g (r, t) := by
  obtain ⟨g, hg, h⟩ := fourth_order_identity (integrated_smooth he hr)
  have h₀ (t : ℝ) (x : Point D) : coefficient E 0 (t, -x) = coefficient E 0 (t, x) := by
    rw [coefficient_zero, coefficient_zero, hp, neg_zero]
  have h₁ (t : ℝ) (x : Point D) : coefficient E 1 (t, -x) = -coefficient E 1 (t, x) := by
    rw [coefficient_neg (f := E) (x := (t, x)) (y := (t, -x)) (fun r ↦ hp r t x),
      pow_one, neg_one_mul]
  refine ⟨g, hg, fun r t ↦ ?_⟩
  have hs (n : ℕ) (hn : Odd n) : coefficient (integrated R E) n t = 0 := by
    have hh (s : ℝ) : integrated R E (-s, t) = integrated R E (s, t) := integrated_even hp s t
    rw [coefficient, odd_derivative_zero (f := fun s ↦ integrated R E (s, t)) hh hn, zero_div]
  have hz : integrated R E (0, t) = 0 := sub_self _
  rw [h, hz, hs 1 (by decide), hs 3 (by decide), integrated_coefficient he hr,
    odd_mean (coefficient_smooth he 0) (coefficient_smooth he 1) h₀ h₁]
  ring

end ExactExpansion

/-! ## The smooth extension of the Haar logarithm near the origin -/

open Aperanton.LieExpHaarJacobian4D (haarExpJacobian_neg)

section DensityLog

variable {N : Fin 4 → ℕ} [∀ j, NeZero (N j)] (S : Finset (Link4D N))

def volumeAction (p : Profile (dim S)) := -smoothLog (density S p.1 p.2.2)

theorem volume_smooth : ContDiff ℝ ∞ (volumeAction S) :=
  (smoothLog_smooth.comp (full_density_smooth S)).neg

theorem density_zero (x : Point (dim S)) : density S 0 x = 1 := by
  simp [density]

theorem density_even (τ : ℝ) (x : Point (dim S)) : density S (-τ) x = density S τ x := by
  simp only [density, neg_smul, haarExpJacobian_neg]

theorem density_reverse (τ : ℝ) (x : Point (dim S)) : density S τ (-x) = density S (-τ) x := by
  have hn (e : Link4D N) : generator S (-x) e = -generator S x e := by
    rw [generator, generator, charge_neg, cartan_neg, Pi.neg_apply, Pi.neg_apply]
    exact Subtype.ext (algebra_neg _ _).symm
  simp only [density, hn, smul_neg, neg_smul]

theorem volume_zero (t : ℝ) (x : Point (dim S)) : volumeAction S (0, t, x) = 0 := by
  rw [volumeAction, density_zero, smoothLog_eq (by norm_num), Real.log_one, neg_zero]

theorem volume_one (t : ℝ) (x : Point (dim S)) : coefficient (volumeAction S) 1 (t, x) = 0 := by
  have hh (r : ℝ) : volumeAction S (-r, t, x) = volumeAction S (r, t, x) := by
    rw [volumeAction, density_even, volumeAction]
  rw [coefficient, odd_derivative_zero (f := fun r ↦ volumeAction S (r, t, x)) hh
    (by decide : Odd 1), zero_div]

theorem density_domain (R : ℝ) :
    ∃ δ > 0, ∀ τ : ℝ, |τ| ≤ δ → ∀ x : Point (dim S),
      (∀ i, x i ∈ Set.Icc (-R) R) → 1 / 2 ≤ density S τ x := by
  let P := {p : Profile (dim S) | 1 / 2 < density S p.1 p.2.2}
  have ho : IsOpen P := isOpen_lt continuous_const (full_density_smooth S).continuous
  have h₀ (x : Point (dim S)) : ((0 : ℝ), (0 : ℝ), x) ∈ P := by
    change 1 / 2 < density S 0 x
    rw [density_zero]
    norm_num
  obtain ⟨δ, hd, hδ⟩ := uniform_profile_neighborhood R ho h₀
  refine ⟨δ, hd, fun τ hτ x hx ↦ ?_⟩
  have h : 1 / 2 < density S τ x := hδ τ hτ 0 (by rw [abs_zero]; exact hd.le) x hx
  exact h.le

theorem volume_two (t : ℝ) (x : Point (dim S)) :
    coefficient (volumeAction S) 2 (t, x) = jac S (t, x) := by
  let R := ‖x‖ + 1
  have hr : 0 < R := by unfold R; positivity
  have hx (i : Fin (dim S)) : x i ∈ Set.Icc (-R) R := by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨M, _, hM⟩ := density_expansion S hr
  obtain ⟨δ, hd, hδ⟩ := density_domain S R
  let F := slopeAtZero (slopeAtZero (volumeAction S))
  have hf : ContDiff ℝ ∞ F := slope_smooth (slope_smooth (volume_smooth S))
  have h₀ : rate (volumeAction S) (0, t, x) = 0 :=
    (coefficient_slope_zero (volume_smooth S) (t, x)).symm.trans (volume_one S t x)
  have h₂ : F (0, t, x) = coefficient (volumeAction S) 2 (t, x) := by
    rw [← coefficient_slope (volume_smooth S) 1,
      ← coefficient_slope (slope_smooth (volume_smooth S)) 0, coefficient_zero]
  have hc : Continuous (fun r ↦ |F (r, t, x) - jac S (t, x)|) :=
    ((hf.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const).abs
  have hm : Continuous (fun r : ℝ ↦ M * r ^ 2) := continuous_const.mul (continuous_id.pow _)
  have hl : ∀ᶠ r in 𝓝[>] (0 : ℝ), |F (r, t, x) - jac S (t, x)| ≤ M * r ^ 2 := by
    have hu : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * (30 * R + 1) ≤ 1 :=
      (continuous_id.mul continuous_const : Continuous (fun r : ℝ ↦ r * (30 * R + 1)))
        |>.continuousWithinAt.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hu, mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds hd)] with r hh h₁ h₂'
    have hp : 0 < r := hh
    have hw : 1 / 2 ≤ density S r x := hδ r (by rw [abs_of_pos hp]; exact h₂') x hx
    rw [show F (r, t, x) = _ from double_slope (volume_smooth S) hp.ne' (t, x),
      volume_zero, h₀, mul_zero, sub_zero, sub_zero, volumeAction, smoothLog_eq hw,
      div_sub' (by positivity : r ^ 2 ≠ 0), abs_div, abs_of_pos (by positivity : 0 < r ^ 2),
      div_le_iff₀ (by positivity : 0 < r ^ 2)]
    exact (hM r hp h₁ t x hx).trans_eq (by ring)
  have h := le_of_tendsto_of_tendsto (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    (hm.continuousWithinAt (x := 0) (s := Set.Ioi 0)) hl
  simpa [h₂, sub_eq_zero] using h

end DensityLog

section ProfileSymmetry

variable {D : ℕ}

theorem leading_reverse {A : Profile D → ℝ} (ha : ContDiff ℝ ∞ A)
    (hp : ∀ r t x, A (r, t, -x) = A (-r, t, x)) (r t : ℝ) (x : Point D) :
    slopeAtZero (slopeAtZero A) (r, t, -x) = slopeAtZero (slopeAtZero A) (-r, t, x) := by
  have h (n : ℕ) : coefficient A n (t, -x) = (-1 : ℝ) ^ n * coefficient A n (t, x) :=
    coefficient_neg (f := A) (fun u ↦ hp u t x) n
  by_cases hr : r = 0
  · have he (z : Point D) : slopeAtZero (slopeAtZero A) (0, t, z) = coefficient A 2 (t, z) := by
      rw [← coefficient_slope ha 1, ← coefficient_slope (slope_smooth ha) 0, coefficient_zero]
    rw [hr, neg_zero, he, he, h, even_two.neg_one_pow, one_mul]
  rw [double_slope ha hr, double_slope ha (neg_ne_zero.mpr hr),
    hp, hp 0, neg_zero, ← coefficient_slope_zero ha, ← coefficient_slope_zero ha,
    h 1, pow_one, neg_one_mul, mul_neg, neg_mul, neg_sq]

theorem centered_reverse {A B C : Profile D → ℝ} (ha : ContDiff ℝ ∞ A)
    (pa : ∀ r t x, A (r, t, -x) = A (-r, t, x))
    (pb : ∀ r t x, B (r, t, -x) = B (-r, t, x))
    (pc : ∀ r t x, C (r, t, -x) = C (-r, t, x))
    (r t : ℝ) (x : Point D) :
    centeredProfile A B C (r, t, -x) = centeredProfile A B C (-r, t, x) := by
  simp only [centeredProfile, Pi.add_apply, leading_reverse ha pa, pb, pc, neg_zero, neg_mul,
    mul_neg, neg_neg]

end ProfileSymmetry

/-! ## Proportional sharpness and the Wilson vertices -/

section SharpVertices

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ) (α : ℝ)

def sharpProfile : Profile (dim S) → ℝ :=
  centeredProfile (scaledWilson S a b α) (radialAction S a Nc) (radialChange S a Nc α) +
    volumeAction S

def sharpHessian := wilson S a 2 + coefficient (angularAction S a b α) 2
def sharpCubic := wilson S a 3 + coefficient (angularAction S a b α) 3 +
  coefficient (radialAction S a Nc) 1
def sharpQuartic := wilson S a 4 + coefficient (angularAction S a b α) 4 +
  coefficient (radialAction S a Nc) 2 + jac S

theorem sharp_smooth {α : ℝ} (ha : 0 < α) : ContDiff ℝ ∞ (sharpProfile S a b α) :=
  (centeredProfile_smooth (scaledWilson_smooth S a b α) (radial_smooth S a)
    (radialChange_smooth S a ha)).add (volume_smooth S)

theorem scaledWilson_reverse (τ t : ℝ) (x : Point (dim S)) :
    scaledWilson S a b α (τ, t, -x) = scaledWilson S a b α (-τ, t, x) := by
  simp only [scaledWilson, Pi.add_apply, actionProfile, action, field_reverse, angular_reverse]

theorem sharp_reverse (τ t : ℝ) (x : Point (dim S)) :
    sharpProfile S a b α (τ, t, -x) = sharpProfile S a b α (-τ, t, x) := by
  have h := centered_reverse (scaledWilson_smooth S a b α) (scaledWilson_reverse S a b α)
    (B := radialAction S a Nc) (C := radialChange S a Nc α)
    (fun r t x ↦ radial_reverse S a t x r) (fun r t x ↦ radialChange_reverse S a α t x r)
  simp only [sharpProfile, Pi.add_apply, h, volumeAction, density_reverse]

theorem scaledWilson_coeff {n : ℕ} (hn : 0 < n) (t : ℝ) (x : Point (dim S)) :
    coefficient (scaledWilson S a b α) n (t, x) =
      wilson S a n (t, x) + coefficient (angularAction S a b α) n (t, x) := by
  have hs : ContDiff ℝ ∞ (actionProfile S a) := sample_action_smooth S a
  rw [scaledWilson, coefficient_sum hs (angular_smooth S a b α)]
  exact congrArg (· + _) (action_coeff S a t x hn)

theorem sharp_zero : coefficient (sharpProfile S a b α) 0 = sharpHessian S a b α := by
  funext ⟨t, x⟩
  have hn : coefficient (centeredProfile (scaledWilson S a b α)
      (radialAction S a Nc) (radialChange S a Nc α)) 0 (t, x) =
      coefficient (scaledWilson S a b α) 2 (t, x) :=
    centeredProfile_zero (scaledWilson_smooth S a b α) _ _ _
  rw [coefficient_zero] at hn
  rw [coefficient_zero, sharpProfile, Pi.add_apply, hn, volume_zero, add_zero, sharpHessian,
    Pi.add_apply, scaledWilson_coeff S a b α (by decide : 0 < 2)]

theorem sharp_one {α : ℝ} (ha : 0 < α) :
    coefficient (sharpProfile S a b α) 1 = sharpCubic S a b α := by
  funext ⟨t, x⟩
  have hA := scaledWilson_smooth S a b α
  have hB := radial_smooth (Nc := Nc) S a
  have hC := radialChange_smooth (Nc := Nc) S a ha
  rw [sharpProfile, coefficient_sum (centeredProfile_smooth hA hB hC) (volume_smooth S),
    volume_one, add_zero, centeredProfile_one hA hB hC,
    scaledWilson_coeff S a b α (by decide : 0 < 3)]
  rfl

theorem sharp_two {α : ℝ} (ha : 0 < α) :
    coefficient (sharpProfile S a b α) 2 = sharpQuartic S a b α := by
  funext ⟨t, x⟩
  have hA := scaledWilson_smooth S a b α
  have hB := radial_smooth (Nc := Nc) S a
  have hC := radialChange_smooth (Nc := Nc) S a ha
  rw [sharpProfile, coefficient_sum (centeredProfile_smooth hA hB hC) (volume_smooth S),
    volume_two, centeredProfile_two hA hB hC _ (radialChange_zero S a α t x),
    scaledWilson_coeff S a b α (by decide : 0 < 4)]
  rfl

theorem sharpHessian_smooth : ContDiff ℝ ∞ (sharpHessian S a b α) :=
  (wilson_smooth S a 2).add (coefficient_smooth (angular_smooth S a b α) 2)

theorem sharpCubic_smooth : ContDiff ℝ ∞ (sharpCubic S a b α) :=
  ((wilson_smooth S a 3).add (coefficient_smooth (angular_smooth S a b α) 3)).add
    (coefficient_smooth (radial_smooth S a) 1)

theorem sharpQuartic_smooth : ContDiff ℝ ∞ (sharpQuartic S a b α) :=
  (((wilson_smooth S a 4).add (coefficient_smooth (angular_smooth S a b α) 4)).add
    (coefficient_smooth (radial_smooth S a) 2)).add (jac_smooth S)

theorem angular_reflects (hN : ∀ i, N i = 2 * Nc i) (n : ℕ) :
    Reflects (flipIndex S) (coefficient (angularAction S a b α) n) := by
  intro t x
  simp only [coefficient, angular_mirror S a b α hN]

theorem radial_reflects (hN : ∀ i, N i = 2 * Nc i) (n : ℕ) :
    Reflects (flipIndex S) (coefficient (radialAction S a Nc) n) := by
  intro t x
  simp only [coefficient, radial_mirror S a hN]

theorem sharpHessian_reflects (hN : ∀ i, N i = 2 * Nc i) :
    Reflects (flipIndex S) (sharpHessian S a b α) := by
  intro t x
  exact congrArg₂ (· + ·) (wilson_reflects S a 2 t x) (angular_reflects S a b α hN 2 t x)

theorem sharpCubic_reflects (hN : ∀ i, N i = 2 * Nc i) :
    Reflects (flipIndex S) (sharpCubic S a b α) := by
  intro t x
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (wilson_reflects S a 3 t x) (angular_reflects S a b α hN 3 t x))
    (radial_reflects S a hN 1 t x)

theorem sharpQuartic_reflects (hN : ∀ i, N i = 2 * Nc i) :
    Reflects (flipIndex S) (sharpQuartic S a b α) := by
  intro t x
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (wilson_reflects S a 4 t x) (angular_reflects S a b α hN 4 t x))
    (radial_reflects S a hN 2 t x)) (jac_reflects S t x)

def sharpCoefficient (R : ℝ) :=
  connected R (sharpHessian S a b α) (sharpCubic S a b α) (sharpQuartic S a b α)

def sharpCurvature (R : ℝ) :=
  curvature R (sharpHessian S a b α) (sharpCubic S a b α) (sharpQuartic S a b α)

theorem sharp_curvature_eq {R : ℝ} (hr : 0 < R) :
    iteratedDeriv 2 (sharpCoefficient S a b α R) 0 = sharpCurvature S a b α R :=
  curvature_eq hr (sharpHessian_smooth S a b α) (sharpCubic_smooth S a b α)
    (sharpQuartic_smooth S a b α)

theorem sharp_curvature_bound (hN : ∀ i, N i = 2 * Nc i) {R : ℝ} (hr : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      |sharpCoefficient S a b α R t - sharpCoefficient S a b α R 0 -
        1 / 2 * sharpCurvature S a b α R * t ^ 2| ≤ C * t ^ 4 :=
  curvature_bound hr (sharpHessian_smooth S a b α) (sharpCubic_smooth S a b α)
    (sharpQuartic_smooth S a b α) (sharpHessian_reflects S a b α hN)
    (sharpCubic_reflects S a b α hN) (sharpQuartic_reflects S a b α hN)

theorem sharp_integral_formula {α R : ℝ} (ha : 0 < α) (hr : 0 < R) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ r t : ℝ,
      integrated R (sharpProfile S a b α) (r, t) =
        -r ^ 2 * sharpCoefficient S a b α R t + r ^ 4 * g (r, t) := by
  have he := integrated_remainder (sharp_smooth S a b ha) (sharp_reverse S a b α) hr
  simpa only [sharp_zero, sharp_one S a b ha, sharp_two S a b ha, sharpCoefficient] using he

theorem sharp_curvature_split (R : ℝ) (hr : 0 < R) :
    let H := sharpHessian S a b α
    let B₁ := coefficient (angularAction S a b α) 3 + coefficient (radialAction S a Nc) 1
    let B₂ := coefficient (angularAction S a b α) 4 + coefficient (radialAction S a Nc) 2
    sharpCurvature S a b α R =
      curvature R H (wilson S a 3) (quartic S a) +
        second R H (wilson S a 3 * B₁) 0 + curvature R H B₁ B₂ := by
  intro H B₁ B₂
  have h₁ : ContDiff ℝ ∞ B₁ := (coefficient_smooth (angular_smooth S a b α) 3).add
    (coefficient_smooth (radial_smooth S a) 1)
  have h₂ : ContDiff ℝ ∞ B₂ := (coefficient_smooth (angular_smooth S a b α) 4).add
    (coefficient_smooth (radial_smooth S a) 2)
  have hu : sharpCubic S a b α = wilson S a 3 + B₁ := by unfold sharpCubic B₁; abel
  have hv : sharpQuartic S a b α = quartic S a + B₂ := by unfold sharpQuartic quartic B₂; abel
  rw [sharpCurvature, hu, hv]
  exact curvature_add hr (sharpHessian_smooth S a b α) (wilson_smooth S a 3)
    (quartic_smooth S a) h₁ h₂

end SharpVertices

/-! ## Evaluation on the Haar pullback of the Wilson integrand -/

section WilsonRatio

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ) (α : ℝ)

def blockWeight (κ : ℝ) (p : Profile (dim S)) :=
  stapledBlockKer SU2Group chi (α * κ) (sample S a p) (target b p.2.1) *
    wilsonBoltzmann4D chi κ (sample S a p)

theorem blockWeight_eq (κ : ℝ) (p : Profile (dim S)) :
    blockWeight S a b α κ p =
      Real.exp (2 * κ * Fintype.card (Plaquette4D N) - κ * actionProfile S a p -
        kernelEnergy S a b (α * κ) p) := by
  rcases p with ⟨τ, t, x⟩
  rw [blockWeight, sample]
  change _ * wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq κ _ = _
  rw [action_boltzmann, kernelEnergy, sample, sub_neg_eq_add, Real.exp_add,
    Real.exp_log (stapledBlockKer_pos SU2Group chi_cont (α * κ) _ _), sub_eq_add_neg,
    ← neg_mul, Real.exp_add, mul_comm]
  rfl

theorem blockWeight_pos (κ : ℝ) (p : Profile (dim S)) : 0 < blockWeight S a b α κ p := by
  rw [blockWeight_eq]
  exact Real.exp_pos _

def source (t : ℝ) (x : Point (dim S)) := coefficient (scaledWilson S a b α) 1 (t, x)

theorem source_eq (t : ℝ) (x : Point (dim S)) :
    source S a b α t x = wilson S a 1 (t, x) + coefficient (angularAction S a b α) 1 (t, x) :=
  scaledWilson_coeff S a b α (by decide) t x

def centeredRatio (κ t : ℝ) (x : Point (dim S)) :=
  blockWeight S a b α κ (stepSize κ, t, x) / blockWeight S a b α κ (0, t, x) *
    Real.exp (κ * stepSize κ * source S a b α t x) * density S (stepSize κ) x

theorem centeredRatio_exact {α κ : ℝ} (ha : 0 < α) (hk : 0 < κ)
    (t : ℝ) (x : Point (dim S))
    (hp : regular S a Nc (stepSize κ, t, x)) (hz : regular S a Nc (0, t, x))
    (hj : 1 / 2 ≤ density S (stepSize κ) x) :
    centeredRatio S a b α κ t x =
      Real.exp (-sharpProfile S a b α (stepSize κ, t, x)) := by
  have he := kernelEnergy_separated S a b ha hk hp
  have h₀ := kernelEnergy_separated S a b ha hk hz
  have hs : stepSize κ ≠ 0 := by unfold stepSize; positivity
  have hd : 0 < density S (stepSize κ) x := by linarith
  rw [centeredRatio, blockWeight_eq, blockWeight_eq, ← Real.exp_sub, ← Real.exp_add,
    ← Real.exp_log hd, ← Real.exp_add, he, h₀]
  congr 1
  rw [sharpProfile, Pi.add_apply, centeredProfile, Pi.add_apply, Pi.add_apply,
    double_slope (scaledWilson_smooth S a b α) hs, ← coefficient_slope_zero
      (scaledWilson_smooth S a b α), volumeAction, smoothLog_eq hj, source]
  simp only [scaledWilson, Pi.add_apply, radialChange]
  rw [div_eq_mul_inv, size_sq hk, inv_inv]
  have h₁ : stepSize κ * stepSize κ = κ⁻¹ := by rw [← sq, size_sq hk]
  rw [← mul_assoc (stepSize κ) (stepSize κ), h₁]
  ring

theorem centeredRatio_domain {α R : ℝ} (ha : 0 < α) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ κ, K ≤ κ → ∀ t : ℝ, |t| ≤ δ → ∀ x : Point (dim S),
        (∀ i, x i ∈ Set.Icc (-R) R) → centeredRatio S a b α κ t x =
          Real.exp (-sharpProfile S a b α (stepSize κ, t, x)) := by
  obtain ⟨δ, hd, hv⟩ := regular_domain S a Nc R
  obtain ⟨η, hn, hj⟩ := density_domain S R
  have h : ∀ᶠ κ in atTop, stepSize κ ∈ Set.Ioo (-(min δ η)) (min δ η) :=
    stepSize_limit (Ioo_mem_nhds (neg_neg_of_pos (lt_min hd hn)) (lt_min hd hn))
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  refine ⟨δ, max K 1, hd, lt_max_of_lt_right zero_lt_one, fun κ hk t ht x hx ↦ ?_⟩
  have hs := (abs_lt.mpr (hK κ (le_of_max_le_left hk))).le
  have hκ := zero_lt_one.trans_le (le_of_max_le_right hk)
  exact centeredRatio_exact S a b ha hκ t x (hv _ ((le_min_iff.mp hs).1) t ht x hx)
    (hv 0 (by rw [abs_zero]; exact hd.le) t ht x hx) (hj _ ((le_min_iff.mp hs).2) x hx)

def sharpFreeEnergy (R κ t : ℝ) :=
  -Real.log ((∫ x in boxSet (dim S) (-R) R, centeredRatio S a b α κ t x) /
    boxIntegral R (fun p ↦ Real.exp (-sharpHessian S a b α p)) t)

theorem sharpFreeEnergy_eq {α κ R : ℝ} (ha : 0 < α) (hr : 0 < R)
    (t : ℝ) (he : ∀ x : Point (dim S), (∀ i, x i ∈ Set.Icc (-R) R) →
      centeredRatio S a b α κ t x = Real.exp (-sharpProfile S a b α (stepSize κ, t, x))) :
    sharpFreeEnergy S a b α R κ t = integrated R (sharpProfile S a b α) (stepSize κ, t) := by
  let H := sharpProfile S a b α
  have hs : ContDiff ℝ ∞ H := sharp_smooth S a b ha
  have hcont (r : ℝ) : Continuous (fun x ↦ H (r, t, x)) :=
    (smooth_slice (profile_slice hs t) r).continuous
  have hI : (∫ x in boxSet (dim S) (-R) R, centeredRatio S a b α κ t x) =
      boxIntegral R (fun p ↦ Real.exp (-slice H t p)) (stepSize κ) := by
    have hc : Continuous (fun x ↦ Real.exp (-slice H t (stepSize κ, x))) :=
      Real.continuous_exp.comp (hcont _).neg
    rw [boxIntegral, boxIterIntegral_eq_setIntegral (by linarith : -R ≤ R) _ hc]
    exact setIntegral_congr_fun (isCompact_boxSet _ _ _).measurableSet
      (fun x hx ↦ he x fun i ↦ hx i (Set.mem_univ _))
  have hz (r : ℝ) : 0 < boxIntegral R (fun p ↦ Real.exp (-slice H t p)) r :=
    boxPartition_pos (by linarith : -R < R) (hcont r)
  have h₀ : boxIntegral R (fun p ↦ Real.exp (-sharpHessian S a b α p)) t =
      boxIntegral R (fun p ↦ Real.exp (-slice H t p)) 0 := by
    rw [← sharp_zero]
    simp only [boxIntegral, coefficient_zero, slice, H]
  rw [sharpFreeEnergy, hI, h₀, Real.log_div (hz _).ne' (hz _).ne', integrated,
    logIntegral, logIntegral]
  unfold H
  ring

theorem sharp_remainder {α R : ℝ} (ha : 0 < α) (hr : 0 < R) :
    ∃ (δ K : ℝ) (g : ℝ × ℝ → ℝ), 0 < δ ∧ 0 < K ∧ ContDiff ℝ ∞ g ∧
      ∀ κ, K ≤ κ → ∀ t, |t| ≤ δ →
        sharpFreeEnergy S a b α R κ t =
          -κ⁻¹ * sharpCoefficient S a b α R t + (κ ^ 2)⁻¹ * g (stepSize κ, t) := by
  obtain ⟨δ, K, hd, hk, he⟩ := centeredRatio_domain (R := R) S a b ha
  obtain ⟨g, hg, h⟩ := sharp_integral_formula S a b ha hr
  refine ⟨δ, K, g, hd, hk, hg, fun κ hκ t ht ↦ ?_⟩
  rw [sharpFreeEnergy_eq S a b ha hr t (he κ hκ t ht), h, size_sq (hk.trans_le hκ),
    size_four (hk.trans_le hκ)]

end WilsonRatio

section Differentiated

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (a : Link4D N → ℝ) (b : Link4D Nc → ℝ)

/-- The background interval is independent of the derivative order. -/
theorem sharp_derivative {α R : ℝ} (ha : 0 < α) (hr : 0 < R) :
    ∃ δ > 0, ∀ n : ℕ, ∃ D K : ℝ, 0 ≤ D ∧ 0 < K ∧
      ∀ κ : ℝ, K ≤ κ → ∀ t : ℝ, |t| < δ →
      |iteratedDeriv n (sharpFreeEnergy S a b α R κ) t +
        iteratedDeriv n (sharpCoefficient S a b α R) t / κ| ≤ D / κ ^ 2 := by
  obtain ⟨δ, K, g, hd, hk, hg, he⟩ := sharp_remainder S a b ha hr
  have hc : ContDiff ℝ ∞ (sharpCoefficient S a b α R) := connected_smooth hr
    (sharpHessian_smooth S a b α) (sharpCubic_smooth S a b α) (sharpQuartic_smooth S a b α)
  exact ⟨δ, hd, remainder_derivative hk hg hc he⟩

theorem sharp_response {α R : ℝ} (ha : 0 < α) (hr : 0 < R) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 < K ∧ ∀ κ, K ≤ κ →
      |iteratedDeriv 2 (sharpFreeEnergy S a b α R κ) 0 +
        sharpCurvature S a b α R / κ| ≤ D / κ ^ 2 := by
  obtain ⟨δ, hd, h⟩ := sharp_derivative S a b ha hr
  obtain ⟨D, K, hp, hk, hb⟩ := h 2
  refine ⟨D, K, hp, hk, fun κ hκ ↦ ?_⟩
  rw [← sharp_curvature_eq S a b α hr]
  exact hb κ hκ 0 (by rwa [abs_zero])

theorem sharp_freeEnergy_bound (hN : ∀ i, N i = 2 * Nc i)
    {α R : ℝ} (ha : 0 < α) (hr : 0 < R) :
    ∃ δ C D K : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 < K ∧
      ∀ κ : ℝ, K ≤ κ → ∀ t : ℝ, |t| < δ →
      |sharpFreeEnergy S a b α R κ t - sharpFreeEnergy S a b α R κ 0 -
        (-(1 / 2 * sharpCurvature S a b α R * t ^ 2)) / κ| ≤
          C * t ^ 4 / κ + D / κ ^ 2 := by
  obtain ⟨δ, hd, h⟩ := sharp_derivative S a b ha hr
  obtain ⟨D, K, hp, hk, hb⟩ := h 0
  simp only [iteratedDeriv_zero] at hb
  obtain ⟨C, hc, hC⟩ := sharp_curvature_bound S a b α hN hr
  refine ⟨min δ 1, C, 2 * D, K, lt_min hd zero_lt_one, hc, by positivity, hk,
    fun κ hκ t ht ↦ ?_⟩
  have h₀ := abs_le.mp (hb κ hκ 0 (by rwa [abs_zero]))
  have h₁ := abs_le.mp (hb κ hκ t (lt_min_iff.mp ht).1)
  have h₂ := abs_le.mp (hC t (lt_min_iff.mp ht).2.le)
  have hl := div_le_div_of_nonneg_right h₂.1 (hk.trans_le hκ).le
  have hu := div_le_div_of_nonneg_right h₂.2 (hk.trans_le hκ).le
  rw [sub_div, sub_div, neg_div] at hl
  rw [sub_div, sub_div] at hu
  rw [mul_div_assoc 2 D, neg_div]
  exact abs_le.mpr ⟨by linarith only [h₁.1, h₀.2, hu], by linarith only [h₁.2, h₀.1, hl]⟩

end Differentiated

/-! ## Removing the linear source on a fixed fine chart

Keep the center of the fine chart at the identity and vary only the
coarse links. The term linear in the fine fluctuation vanishes at
zero background. Away from that point we use the exact angular tilt,
including its variance in the second derivative.
-/

open Aperanton.SU2StapledNormalizer4D (align)

theorem chi_upper (g : SU2Group) : chi g ≤ 2 := by
  have h := (le_abs_self _).trans (abs_charPlaq_le_dim SU2Group su2FundRep g)
  norm_num at h
  exact h

theorem chi_one_eq : chi 1 = 2 := by
  change (Matrix.trace (1 : Square 2)).re = 2
  simp

section FlatStationarity

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] (S : Finset (Link4D N))
    (a : Link4D N → ℝ)

theorem action_nonneg (p : Profile (dim S)) : 0 ≤ actionProfile S a p :=
  Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (chi_upper _)

theorem action_at_flat (x : Point (dim S)) :
    actionProfile S a (0, 0, x) = 0 := by
  change (∑ l : Plaquette4D N, (2 - chi (plaquetteHolonomy4D (sample S a (0, 0, x)) l))) = 0
  simp [sample_flat, plaquetteHolonomy4D, chi_one_eq]

omit [∀ j, NeZero (N j)] in
theorem unit_action (l : Link4D Nc) (v : SU2Group) :
    stapledLinkAct chi 1 (1 : Link4D N → SU2Group) l v = chi v := by
  simp only [stapledLinkAct, stapledPathHolonomy_one, inv_one, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, card_faceOffsets4D, nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

variable [∀ j, NeZero (Nc j)] (b : Link4D Nc → ℝ) (α : ℝ)

theorem angular_flat (t : ℝ) (x : Point (dim S)) :
    angularAction S (fun _ ↦ 0) b α (0, t, x) =
      ∑ l : Link4D Nc, α * (2 - chi (target b t l)) := by
  have he : sample S (fun _ ↦ 0) (0, t, x) = 1 := by
    funext e
    simp [sample, field, perturbed, angle, motion_origin, su2DiagRot_zero]
  unfold angularAction radius
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hr : 1 / 2 ≤ pathRadius (1 : Link4D N → SU2Group) l ^ 2 := by
    rw [radius_at_one]
    norm_num
  rw [he, smoothRadius_eq _ _ hr, radius_at_one, mul_one, unit_action]

theorem angular_zero (x : Point (dim S)) : angularAction S a b α (0, 0, x) = 0 := by
  unfold angularAction radius
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hr : 1 / 2 ≤ pathRadius (1 : Link4D N → SU2Group) l ^ 2 := by
    rw [radius_at_one]
    norm_num
  rw [sample_flat, smoothRadius_eq _ _ hr, radius_at_one, unit_action, target,
    zero_mul, su2DiagRot_zero, chi_one_eq]
  ring

theorem angular_nonneg {α : ℝ} (ha : 0 ≤ α) {p : Profile (dim S)} (hp : regular S a Nc p) :
    0 ≤ angularAction S a b α p := by
  refine Finset.sum_nonneg fun l _ ↦ mul_nonneg ha ?_
  have hpos : 0 < pathRadius (sample S a p) l := by
    nlinarith [hp l, radius_nonneg (sample S a p) l]
  obtain ⟨g, hg⟩ := align (sample S a p) l hpos
  rw [radius, smoothRadius_eq _ _ (hp l), hg, one_mul, mul_comm (2 : ℝ)]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (chi_upper _) hpos.le)

theorem source_zero {α : ℝ} (ha : 0 ≤ α) (x : Point (dim S)) :
    source S a b α 0 x = 0 := by
  obtain ⟨δ, hd, h⟩ := regular_domain S a Nc ‖x‖
  have hm : IsLocalMin (fun r : ℝ ↦ scaledWilson S a b α (r, 0, x)) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with r hr
    have hr' : |r| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hr
    have hp := h r hr'.le 0 (by simpa using hd.le) x fun i ↦ by
      simpa [Real.norm_eq_abs, abs_le] using norm_le_pi_norm x i
    change actionProfile S a (0, 0, x) + angularAction S a b α (0, 0, x) ≤
      actionProfile S a (r, 0, x) + angularAction S a b α (r, 0, x)
    rw [action_at_flat, angular_zero, zero_add]
    exact add_nonneg (action_nonneg _ _ _) (angular_nonneg _ _ _ ha hp)
  rw [source, coefficient, iteratedDeriv_one, hm.deriv_eq_zero, zero_div]

end FlatStationarity

section CoarseTilt

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (b : Link4D Nc → ℝ) (α : ℝ)

omit [∀ j, NeZero (Nc j)] in
theorem frozen_sample (r t : ℝ) (x : Point (dim S)) :
    sample S 0 (r, t, x) = sample S 0 (r, 0, x) := by
  have he : angle S 0 t = angle S 0 0 := by funext l; simp [angle]
  simp only [sample, field, he]

def angularTilt (p : Profile (dim S)) :=
  angularAction S 0 b α p - angularAction S 0 b α (p.1, 0, p.2.2)

theorem angularTilt_smooth : ContDiff ℝ ∞ (angularTilt S b α) :=
  (angular_smooth S 0 b α).sub ((angular_smooth S 0 b α).comp
    (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))))

theorem angularTilt_zero (r : ℝ) (x : Point (dim S)) : angularTilt S b α (r, 0, x) = 0 :=
  sub_self _

theorem angularTilt_reverse (t : ℝ) (x : Point (dim S)) (r : ℝ) :
    angularTilt S b α (r, t, -x) = angularTilt S b α (-r, t, x) := by
  simp only [angularTilt, angular_reverse]

theorem angularTilt_min {α : ℝ} (ha : 0 ≤ α) (x : Point (dim S)) :
    IsLocalMin (fun t : ℝ ↦ angularTilt S b α (0, t, x)) 0 := by
  refine Eventually.of_forall fun t ↦ ?_
  change angularTilt S b α (0, 0, x) ≤ angularTilt S b α (0, t, x)
  rw [angularTilt_zero, angularTilt, angular_zero, sub_zero]
  change 0 ≤ angularAction S (fun _ ↦ 0) b α (0, t, x)
  rw [angular_flat]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ha (sub_nonneg.mpr (chi_upper _))

theorem kernelEnergy_tilt (κ r t : ℝ) (x : Point (dim S)) :
    kernelEnergy S 0 b (α * κ) (r, t, x) - kernelEnergy S 0 b (α * κ) (r, 0, x) =
      κ * angularTilt S b α (r, t, x) := by
  rw [kernelEnergy_sum, kernelEnergy_sum, angularTilt, angularAction, angularAction,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let U := sample S 0 (r, 0, x)
  have hz : 0 < stapledLinkNorm SU2Group chi (α * κ) U l :=
    stapledLinkNorm_pos SU2Group chi_cont _ _ _
  unfold radius
  rw [frozen_sample S r t x, stapledLinkKer, stapledLinkKer,
    Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_div (Real.exp_pos _).ne' hz.ne',
    Real.log_exp, Real.log_exp, linkAct_scale _ _ _ (α * κ), linkAct_scale _ _ _ (α * κ)]
  ring

theorem blockWeight_tilt (κ r t : ℝ) (x : Point (dim S)) :
    blockWeight S 0 b α κ (r, t, x) = blockWeight S 0 b α κ (r, 0, x) *
      Real.exp (-κ * angularTilt S b α (r, t, x)) := by
  have he : actionProfile S 0 (r, t, x) = actionProfile S 0 (r, 0, x) := by
    have hh : field S 0 t x r = field S 0 0 x r := frozen_sample S r t x
    simp only [actionProfile, action, hh]
  rw [blockWeight_eq, blockWeight_eq, he, ← Real.exp_add]
  congr 1
  linarith only [kernelEnergy_tilt S b α κ r t x]

def vacuum : Family (dim S) := slice (sharpProfile S 0 b α) 0

def biased (κ r : ℝ) : Family (dim S) :=
  fun p ↦ vacuum S b α (r, p.2) + κ * angularTilt S b α (r, p)

theorem sharpVacuum_smooth {α : ℝ} (ha : 0 < α) : ContDiff ℝ ∞ (vacuum S b α) :=
  profile_slice (sharp_smooth S 0 b ha) 0

theorem biased_smooth {α : ℝ} (ha : 0 < α) (κ r : ℝ) :
    ContDiff ℝ ∞ (biased S b α κ r) :=
  ((sharpVacuum_smooth S b ha).comp (contDiff_const.prodMk contDiff_snd)).add
    (contDiff_const.mul ((angularTilt_smooth S b α).comp (contDiff_const.prodMk contDiff_id)))

theorem biased_zero (κ r : ℝ) (x : Point (dim S)) :
    biased S b α κ r (0, x) = vacuum S b α (r, x) := by
  rw [biased, angularTilt_zero, mul_zero, add_zero]

def chartWeight (R κ t : ℝ) :=
  ∫ x in boxSet (dim S) (-R) R, blockWeight S 0 b α κ (stepSize κ, t, x) * density S (stepSize κ) x

def chartAction (R κ t : ℝ) :=
  -Real.log (chartWeight S b α R κ t / chartWeight S b α R κ 0)

theorem chartWeight_eq {R α : ℝ} (hr : 0 < R) (ha : 0 < α) :
    ∃ K > 0, ∀ κ, K ≤ κ → ∀ t,
      chartWeight S b α R κ t = blockWeight S 0 b α κ (0, 0, 0) *
        boxIntegral R (fun p ↦ Real.exp (-biased S b α κ (stepSize κ) p)) t := by
  obtain ⟨δ, K, hd, hk, h⟩ := centeredRatio_domain (R := R) S 0 b ha
  refine ⟨K, hk, fun κ hκ t ↦ ?_⟩
  have hc := (smooth_slice (biased_smooth S b ha κ (stepSize κ)).neg.exp t).continuous
  rw [chartWeight, boxIntegral, boxIterIntegral_eq_setIntegral (by linarith : -R ≤ R) _ hc,
    ← integral_const_mul]
  refine setIntegral_congr_fun (isCompact_boxSet _ _ _).measurableSet fun x hx ↦ ?_
  have he := h κ hκ 0 (by simpa using hd.le) x fun i ↦ hx i (Set.mem_univ _)
  have h₀ : blockWeight S 0 b α κ (0, 0, x) = blockWeight S 0 b α κ (0, 0, 0) := by
    simp only [blockWeight, sample_flat]
  rw [centeredRatio, source_zero S 0 b ha.le, mul_zero, Real.exp_zero, mul_one, h₀] at he
  rw [blockWeight_tilt S b α κ (stepSize κ) t, biased, neg_add, Real.exp_add]
  change _ = _ * (Real.exp (-sharpProfile S 0 b α (stepSize κ, 0, x)) * _)
  rw [← he, neg_mul]
  have hne := (blockWeight_pos S 0 b α κ (0, 0, 0)).ne'
  field_simp

theorem chartAction_eq {R α : ℝ} (hr : 0 < R) (ha : 0 < α) :
    ∃ K > 0, ∀ κ, K ≤ κ →
      chartAction S b α R κ = fun t ↦ logIntegral R (biased S b α κ (stepSize κ)) t -
        logIntegral R (biased S b α κ (stepSize κ)) 0 := by
  obtain ⟨K, hk, h⟩ := chartWeight_eq S b hr ha
  refine ⟨K, hk, fun κ hκ ↦ ?_⟩
  funext t
  let E := biased S b α κ (stepSize κ)
  have hp (s : ℝ) : 0 < boxIntegral R (fun p ↦ Real.exp (-E p)) s :=
    boxPartition_pos (by linarith : -R < R)
      (smooth_slice (biased_smooth S b ha κ (stepSize κ)) s).continuous
  rw [chartAction, h κ hκ, h κ hκ, mul_div_mul_left _ _ (blockWeight_pos _ _ _ _ _ _).ne',
    Real.log_div (hp t).ne' (hp 0).ne', logIntegral, logIntegral]
  ring

end CoarseTilt

/-! ## Curvature without a centering source

At inverse fluctuation scale squared κ the second derivative of the
logarithmic integral has a direct contribution of order κ and a covariance
with prefactor κ². Stationarity of the first derivative in the flat field
supplies one factor of the fluctuation scale on each side of the covariance.
-/

section Uncentered

open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D (boxProbExpect_const_mul)

variable {D : ℕ} {R : ℝ} {E : Family D} {A : Profile D → ℝ}

def tiltJet (A : Profile D → ℝ) (n : ℕ) : Family D :=
  fun p ↦ iteratedDeriv n (fun t ↦ A (p.1, t, p.2)) 0

theorem tiltJet_smooth (ha : ContDiff ℝ ∞ A) (n : ℕ) : ContDiff ℝ ∞ (tiltJet A n) := by
  have hs : ContDiff ℝ ∞ (fun p : Profile D ↦ A (p.2.1, p.1, p.2.2)) :=
    ha.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  exact (partialD_smooth hs n).comp (contDiff_const.prodMk contDiff_id)

theorem tiltJet_reverse (hp : ∀ r t x, A (r, t, -x) = A (-r, t, x))
    (n : ℕ) (r : ℝ) (x : Point D) : tiltJet A n (r, -x) = tiltJet A n (-r, x) := by
  simp only [tiltJet, hp]

def current (A : Profile D → ℝ) := slopeAtZero (tiltJet A 1)

theorem current_smooth (ha : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (current A) :=
  slope_smooth (tiltJet_smooth ha 1)

theorem current_eq (ha : ContDiff ℝ ∞ A) (h₀ : ∀ x, tiltJet A 1 (0, x) = 0)
    (r : ℝ) (x : Point D) : r * current A (r, x) = tiltJet A 1 (r, x) := by
  rw [current, slope_formula (tiltJet_smooth ha 1), h₀, sub_zero]

def stiffness (R : ℝ) (E : Family D) (A : Profile D → ℝ) (r : ℝ) :=
  mean R E (tiltJet A 2) r - mean R E (current A * current A) r +
    mean R E (current A) r * mean R E (current A) r

theorem stiffness_smooth (hr : 0 < R) (he : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (stiffness R E A) := by
  have hc := current_smooth ha
  have hm := mean_smooth he hc hr
  exact ((mean_smooth he (tiltJet_smooth ha 2) hr).sub
    (mean_smooth he (hc.mul hc) hr)).add (hm.mul hm)

theorem mean_reverse {F : Family D} (r : ℝ) (xE : ∀ x, E (r, -x) = E (-r, x))
    {c : ℝ} (xF : ∀ x, F (r, -x) = c * F (-r, x)) (he : ContDiff ℝ ∞ E)
    (hf : ContDiff ℝ ∞ F) :
    mean R E F r = c * mean R E F (-r) := by
  unfold mean
  rw [← boxProbExpect_const_mul (smooth_slice he (-r)).continuous
    (smooth_slice hf (-r)).continuous]
  unfold boxProbExpect
  rw [← boxIterIntegral_neg_symm D R (fun x ↦ F (r, x) * Real.exp (-E (r, x))),
    ← boxIterIntegral_neg_symm D R (fun x ↦ Real.exp (-E (r, x)))]
  simp only [xE, xF]

theorem stiffness_even (he : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ A)
    (pe : ∀ r x, E (r, -x) = E (-r, x)) (pa : ∀ r t x, A (r, t, -x) = A (-r, t, x))
    (r : ℝ) : stiffness R E A (-r) = stiffness R E A r := by
  by_cases h : r = 0
  · rw [h, neg_zero]
  have hc : ∀ x, current A (r, -x) = -1 * current A (-r, x) := by
    intro x
    apply mul_left_cancel₀ h
    rw [current, slope_formula (tiltJet_smooth ha 1), ← mul_assoc, mul_neg_one,
      slope_formula (tiltJet_smooth ha 1), tiltJet_reverse pa, tiltJet_reverse pa, neg_zero]
  have hc₂ : ∀ x, (current A * current A) (r, -x) =
      1 * (current A * current A) (-r, x) := by
    intro x
    simp only [Pi.mul_apply, hc]
    ring
  have hs := current_smooth ha
  unfold stiffness
  rw [mean_reverse r (pe r) hc he hs, mean_reverse r (pe r) hc₂ he (hs.mul hs),
    mean_reverse r (pe r) (c := 1) (fun x ↦ (tiltJet_reverse pa 2 r x).trans
      (one_mul _).symm) he (tiltJet_smooth ha 2)]
  ring

theorem biased_rates {B : Family D} {κ r : ℝ} (hb : ContDiff ℝ ∞ B)
    (h : ∀ t x, B (t, x) = E (r, x) + κ * A (r, t, x)) (x : Point D) :
    rate B (0, x) = κ * tiltJet A 1 (r, x) ∧
      rate (rate B) (0, x) = κ * tiltJet A 2 (r, x) := by
  have h₁ : deriv (fun t ↦ B (t, x)) = fun t ↦ rate B (t, x) :=
    funext fun t ↦ (rate_deriv hb t x).deriv
  have h₂ : iteratedDeriv 2 (fun t ↦ B (t, x)) 0 = rate (rate B) (0, x) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h₁,
      (rate_deriv (rate_smooth hb) 0 x).deriv]
  have hd (n : ℕ) (hn : 0 < n) :
      iteratedDeriv n (fun t ↦ B (t, x)) 0 = κ * tiltJet A n (r, x) := by
    simp only [h, iteratedDeriv_const_add hn, iteratedDeriv_const_mul_field, tiltJet]
  refine ⟨?_, h₂.symm.trans (hd 2 (by decide))⟩
  have h₀ := hd 1 (by decide)
  rwa [iteratedDeriv_one, h₁] at h₀

theorem exact_stiffness {B : Family D} {κ r : ℝ} (hr : 0 < R) (he : ContDiff ℝ ∞ E)
    (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (h : ∀ t x, B (t, x) = E (r, x) + κ * A (r, t, x))
    (hz : ∀ x, A (r, 0, x) = 0) (h₀ : ∀ x, tiltJet A 1 (0, x) = 0)
    (hk : κ * r ^ 2 = 1) :
    iteratedDeriv 2 (logIntegral R B) 0 = κ * stiffness R E A r := by
  have he₀ (x : Point D) : B (0, x) = E (r, x) := by rw [h, hz, mul_zero, add_zero]
  have hd (x : Point D) : rate B (0, x) = κ * r * current A (r, x) := by
    rw [(biased_rates hb h x).1, mul_assoc, current_eq ha h₀]
  have hd₂ (x : Point D) := (biased_rates hb h x).2
  have hh := (smooth_slice he r).continuous
  have hc := current_smooth ha
  have h₂ : mean R B (rate (rate B)) 0 = κ * mean R E (tiltJet A 2) r := by
    simp only [mean, he₀, hd₂]
    exact boxProbExpect_const_mul hh (smooth_slice (tiltJet_smooth ha 2) r).continuous κ
  have h₁ : mean R B (rate B) 0 = κ * r * mean R E (current A) r := by
    simp only [mean, he₀, hd]
    exact boxProbExpect_const_mul hh (smooth_slice hc r).continuous _
  have hs : (κ * r) * (κ * r) = κ := by
    calc
      _ = κ * (κ * r ^ 2) := by ring
      _ = _ := by rw [hk, mul_one]
  have hm (x : Point D) : (rate B * rate B) (0, x) =
      κ * (current A * current A) (r, x) := by
    simp only [Pi.mul_apply, hd, mul_mul_mul_comm (κ * r) _ (κ * r), hs]
  have h₃ : mean R B (rate B * rate B) 0 = κ * mean R E (current A * current A) r := by
    simp only [mean, he₀, hm]
    exact boxProbExpect_const_mul hh (smooth_slice (hc.mul hc) r).continuous _
  rw [logIntegral_second hb hr, response, h₂, h₁, h₃,
    mul_mul_mul_comm (κ * r) _ (κ * r), hs, stiffness]
  ring

end Uncentered

section Applied

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (b : Link4D Nc → ℝ)

theorem flat_current {α : ℝ} (ha : 0 ≤ α) (x : Point (dim S)) :
    tiltJet (angularTilt S b α) 1 (0, x) = 0 := by
  rw [tiltJet, iteratedDeriv_one]
  exact (angularTilt_min S b ha x).deriv_eq_zero

theorem chartAction_response {α R : ℝ} (hr : 0 < R) (ha : 0 < α) :
    ∃ K > 0, ∀ κ, K ≤ κ →
      iteratedDeriv 2 (chartAction S b α R κ) 0 =
        κ * stiffness R (vacuum S b α) (angularTilt S b α) (stepSize κ) := by
  obtain ⟨K, hk, h⟩ := chartAction_eq S b hr ha
  refine ⟨K, hk, fun κ hκ ↦ ?_⟩
  let f := logIntegral R (biased S b α κ (stepSize κ))
  have h₀ : chartAction S b α R κ = fun t ↦ -f 0 + f t := by
    rw [h κ hκ]
    funext t
    simp only [f, sub_eq_add_neg, add_comm]
  rw [h₀, iteratedDeriv_const_add (by decide : 0 < 2)]
  have hpos := hk.trans_le hκ
  exact exact_stiffness hr (sharpVacuum_smooth S b ha) (angularTilt_smooth S b α)
    (biased_smooth S b ha κ (stepSize κ)) (fun _ _ ↦ rfl)
    (angularTilt_zero S b α _) (flat_current S b ha.le)
    (by rw [size_sq hpos, mul_inv_cancel₀ hpos.ne'])

end Applied

/-! ## Connected contractions in the leading measure

At order zero the rule is ordinary expectation. Each subsequent
derivative differentiates the insertion, pairs it with the energy
derivative, and subtracts the disconnected part of that pairing.
All the integrals on the right are taken with the energy at zero.
-/

section Contractions

variable {D : ℕ} {R : ℝ} {E F : Family D} {A : Profile D → ℝ}

def contraction (R : ℝ) (E : Family D) : ℕ → Family D → ℝ
  | 0, F => mean R E F 0
  | n + 1, F => contraction R E n (rate F) - contraction R E n (F * rate E) +
      ∑ i : Fin (n + 1), (n.choose i : ℝ) * contraction R E i F *
        contraction R E (n - i) (rate E)
termination_by n _ => n
decreasing_by all_goals omega

theorem mean_contraction (hr : 0 < R) (he : ContDiff ℝ ∞ E)
    (hf : ContDiff ℝ ∞ F) (n : ℕ) :
    iteratedDeriv n (mean R E F) 0 = contraction R E n F := by
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    cases n with
    | zero => simp [contraction]
    | succ n =>
      have h₁ := rate_smooth he
      have h₂ := rate_smooth hf
      have h₃ : ContDiff ℝ ∞ (F * rate E) := hf.mul h₁
      have hs := mean_smooth he h₂ hr
      have ht := mean_smooth he h₃ hr
      have hu := mean_smooth he hf hr
      have hv := mean_smooth he h₁ hr
      have hd : deriv (mean R E F) =
          fun t ↦ mean R E (rate F) t - mean R E (F * rate E) t +
            mean R E F t * mean R E (rate E) t := by
        funext t
        rw [(mean_deriv he hf hr t).deriv, response]
        ring
      rw [contraction, iteratedDeriv_succ', hd,
        iteratedDeriv_fun_add (contDiff_infty.mp (hs.sub ht) n).contDiffAt
          (contDiff_infty.mp (hu.mul hv) n).contDiffAt,
        iteratedDeriv_fun_sub (contDiff_infty.mp hs n).contDiffAt
          (contDiff_infty.mp ht n).contDiffAt,
        iteratedDeriv_fun_mul (contDiff_infty.mp hu n).contDiffAt
          (contDiff_infty.mp hv n).contDiffAt,
        ih n (Nat.lt_succ_self n) h₂, ih n (Nat.lt_succ_self n) h₃,
        ← Fin.sum_univ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih i i.isLt hf, ih (n - i) (by omega) h₁]

def loopContraction (R : ℝ) (E : Family D) (A : Profile D → ℝ) (n : ℕ) :=
  (contraction R E n (tiltJet A 2) - contraction R E n (current A * current A) +
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * contraction R E i (current A) *
      contraction R E (n - i) (current A)) / n.factorial

theorem stiffness_contraction (hr : 0 < R) (he : ContDiff ℝ ∞ E)
    (ha : ContDiff ℝ ∞ A) (n : ℕ) :
    iteratedDeriv n (stiffness R E A) 0 / n.factorial = loopContraction R E A n := by
  have hc := current_smooth ha
  have ht := tiltJet_smooth ha 2
  have hs := mean_smooth he ht hr
  have hcc : ContDiff ℝ ∞ (current A * current A) := hc.mul hc
  have hu := mean_smooth he hcc hr
  have hv := mean_smooth he hc hr
  unfold stiffness loopContraction
  rw [iteratedDeriv_fun_add (contDiff_infty.mp (hs.sub hu) n).contDiffAt
        (contDiff_infty.mp (hv.mul hv) n).contDiffAt,
      iteratedDeriv_fun_sub (contDiff_infty.mp hs n).contDiffAt
        (contDiff_infty.mp hu n).contDiffAt,
      iteratedDeriv_fun_mul (contDiff_infty.mp hv n).contDiffAt
        (contDiff_infty.mp hv n).contDiffAt]
  simp only [mean_contraction hr he ht, mean_contraction hr he hcc,
    mean_contraction hr he hc]

theorem stiffness_expansion (hr : 0 < R) (he : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ A)
    (pe : ∀ r x, E (r, -x) = E (-r, x)) (pa : ∀ r t x, A (r, t, -x) = A (-r, t, x)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      |stiffness R E A r - (loopContraction R E A 0 + r ^ 2 * loopContraction R E A 2 +
        r ^ 4 * loopContraction R E A 4)| ≤ M * r ^ 6 := by
  let f : Profile 0 → ℝ := fun p ↦ stiffness R E A p.1
  have hs : ContDiff ℝ ∞ f := (stiffness_smooth hr he ha).comp contDiff_fst
  obtain ⟨M, hM, h⟩ := taylor_profile hs 5 1
  refine ⟨M, hM, fun r h₁ h₂ ↦ ?_⟩
  have hc (n : ℕ) : coefficient f n (0, 0) = loopContraction R E A n :=
    stiffness_contraction hr he ha n
  have ho {n : ℕ} (hn : Odd n) : coefficient f n (0, 0) = 0 := by
    change iteratedDeriv n (stiffness R E A) 0 / _ = 0
    rw [odd_derivative_zero (stiffness_even he ha pe pa) hn, zero_div]
  have hx := h r h₁ h₂ 0 (by norm_num) 0 (fun i ↦ Fin.elim0 i)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ho (by decide : Odd 1),
    ho (by decide : Odd 3), ho (by decide : Odd 5), hc 0, hc 2, hc 4,
    mul_zero, pow_zero, zero_add, add_zero, one_mul] at hx
  exact hx

theorem stiffness_at_scale (hr : 0 < R) (he : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ A)
    (pe : ∀ r x, E (r, -x) = E (-r, x)) (pa : ∀ r t x, A (r, t, -x) = A (-r, t, x)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ κ : ℝ, 1 ≤ κ →
      |κ * stiffness R E A (stepSize κ) - κ * loopContraction R E A 0 -
        loopContraction R E A 2 - loopContraction R E A 4 / κ| ≤ M / κ ^ 2 := by
  obtain ⟨M, hm, h⟩ := stiffness_expansion hr he ha pe pa
  refine ⟨M, hm, fun κ hκ ↦ ?_⟩
  have hk : 0 < κ := zero_lt_one.trans_le hκ
  have hp : 0 < stepSize κ := by unfold stepSize; positivity
  have hb := h (stepSize κ) hp (inv_le_one_of_one_le₀
    (Real.le_sqrt_of_sq_le (by simpa using hκ)))
  have h₁ := mul_le_mul_of_nonneg_left hb hk.le
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk,
    show stepSize κ ^ 6 = stepSize κ ^ 4 * stepSize κ ^ 2 by ring,
    size_sq hk, size_four hk] at h₁
  convert h₁ using 1
  · congr 1
    field_simp
    ring
  · field_simp

end Contractions

section UnforcedWilson

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (b : Link4D Nc → ℝ)

def wilsonLoopCoefficient (α R : ℝ) (n : ℕ) :=
  loopContraction R (vacuum S b α) (angularTilt S b α) (2 * n)

theorem unforced_two_loop {R α : ℝ} (hr : 0 < R) (ha : 0 < α) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 < K ∧ ∀ κ : ℝ, K ≤ κ →
      |iteratedDeriv 2 (chartAction S b α R κ) 0 - κ * wilsonLoopCoefficient S b α R 0 -
        wilsonLoopCoefficient S b α R 1 - wilsonLoopCoefficient S b α R 2 / κ| ≤ M / κ ^ 2 := by
  obtain ⟨K, hk, hg⟩ := chartAction_response S b hr ha
  obtain ⟨M, hm, h⟩ := stiffness_at_scale hr (sharpVacuum_smooth S b ha)
    (angularTilt_smooth S b α) (fun r x ↦ sharp_reverse S 0 b α r 0 x)
    (fun r t x ↦ angularTilt_reverse S b α t x r)
  refine ⟨M, max K 1, hm, lt_max_of_lt_left hk, fun κ hκ ↦ ?_⟩
  rw [hg κ (le_of_max_le_left hκ)]
  exact h κ (le_of_max_le_right hκ)

end UnforcedWilson

/-! ## The two color components seen by a diagonal probe

The first derivative reads the sine component of the staple. The second
derivative reads its cosine component. These components are computed from
the original ordered paths, before any expansion in the fine field.
-/

def parallelPart (P : Square 2) : ℝ := (P 0 0).re + (P 1 1).re

def transversePart (P : Square 2) : ℝ := (P 1 1).im - (P 0 0).im

theorem diagonal_parts (P : Square 2) (t : ℝ) :
    (Matrix.trace (P * (su2DiagRot t).1.1)).re =
      parallelPart P * Real.cos t + transversePart P * Real.sin t := by
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, su2DiagRot,
    Complex.mul_re, parallelPart, transversePart]
  ring

theorem parallel_identity (P : Square 2) : parallelPart P = (Matrix.trace P).re := by
  simp [parallelPart, Matrix.trace, Fin.sum_univ_two]

theorem transverse_identity (P : Square 2) :
    transversePart P = (Matrix.trace (P * (su2DiagRot (Real.pi / 2)).1.1)).re := by
  rw [diagonal_parts, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add]

section Components

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (b : Link4D Nc → ℝ) (α : ℝ)

def stapleMatrix (l : Link4D Nc) (p : ℝ × Point (dim S)) :=
  sourceMatrix 1 (sample S 0 (p.1, 0, p.2)) l

def inPhase (l : Link4D Nc) : Family (dim S) := parallelPart ∘ stapleMatrix S l

def quadrature (l : Link4D Nc) : Family (dim S) := transversePart ∘ stapleMatrix S l

omit [∀ j, NeZero (Nc j)] in
theorem inPhase_eq (l : Link4D Nc) (r : ℝ) (x : Point (dim S)) :
    inPhase S l (r, x) = stapledLinkAct chi 1 (sample S 0 (r, 0, x)) l 1 := by
  rw [inPhase, Function.comp_apply, parallel_identity, source_act]
  change _ = (Matrix.trace (stapleMatrix S l (r, x) * 1)).re
  rw [mul_one]

omit [∀ j, NeZero (Nc j)] in
theorem quadrature_eq (l : Link4D Nc) (r : ℝ) (x : Point (dim S)) :
    quadrature S l (r, x) =
      stapledLinkAct chi 1 (sample S 0 (r, 0, x)) l (su2DiagRot (Real.pi / 2)) := by
  rw [quadrature, Function.comp_apply, transverse_identity, source_act]
  rfl

omit [∀ j, NeZero (Nc j)] in
theorem inPhase_flat (l : Link4D Nc) (x : Point (dim S)) : inPhase S l (0, x) = 2 := by
  rw [inPhase_eq, sample_flat, unit_action, chi_one_eq]

omit [∀ j, NeZero (Nc j)] in
theorem quadrature_flat (l : Link4D Nc) (x : Point (dim S)) :
    quadrature S l (0, x) = 0 := by
  rw [quadrature_eq, sample_flat, unit_action]
  change (Matrix.trace (su2DiagRot (Real.pi / 2)).1.1).re = 0
  simp [Matrix.trace, Fin.sum_univ_two, su2DiagRot]

theorem angularTilt_components (r t : ℝ) (x : Point (dim S)) :
    angularTilt S b α (r, t, x) = ∑ l : Link4D Nc, α *
      (inPhase S l (r, x) * (1 - Real.cos (t * b l)) -
        quadrature S l (r, x) * Real.sin (t * b l)) := by
  rw [angularTilt, angularAction, angularAction, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hf : target b 0 l = 1 := by rw [target, zero_mul, su2DiagRot_zero]
  unfold radius
  rw [frozen_sample S r t x, hf, ← inPhase_eq, source_act, target, diagonal_parts]
  change α * (_ - (inPhase S l (r, x) * _ + quadrature S l (r, x) * _)) - _ = _
  ring

def currentAt (r t : ℝ) (x : Point (dim S)) :=
  ∑ l : Link4D Nc, α * b l *
    (inPhase S l (r, x) * Real.sin (t * b l) - quadrature S l (r, x) * Real.cos (t * b l))

theorem angularTilt_deriv (r t : ℝ) (x : Point (dim S)) :
    HasDerivAt (fun u ↦ angularTilt S b α (r, u, x)) (currentAt S b α r t x) t := by
  simp only [angularTilt_components, currentAt]
  refine HasDerivAt.fun_sum fun l _ ↦ ?_
  have hd := (hasDerivAt_id' t).mul_const (b l)
  refine ((((hd.cos.const_sub 1).const_mul _).sub (hd.sin.const_mul _)).const_mul α).congr_deriv ?_
  ring

theorem currentAt_deriv (r : ℝ) (x : Point (dim S)) :
    HasDerivAt (fun t ↦ currentAt S b α r t x)
      (∑ l : Link4D Nc, α * b l ^ 2 * inPhase S l (r, x)) 0 := by
  unfold currentAt
  refine HasDerivAt.fun_sum fun l _ ↦ ?_
  have hd := (hasDerivAt_id' (0 : ℝ)).mul_const (b l)
  refine (((hd.sin.const_mul _).sub (hd.cos.const_mul _)).const_mul _).congr_deriv ?_
  rw [zero_mul, Real.sin_zero, Real.cos_zero]
  ring

theorem paramagnetic_insertion (r : ℝ) (x : Point (dim S)) :
    tiltJet (angularTilt S b α) 1 (r, x) =
      -(∑ l : Link4D Nc, α * b l * quadrature S l (r, x)) := by
  rw [tiltJet, iteratedDeriv_one, (angularTilt_deriv S b α r 0 x).deriv, currentAt,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

theorem diamagnetic_insertion (r : ℝ) (x : Point (dim S)) :
    tiltJet (angularTilt S b α) 2 (r, x) =
      ∑ l : Link4D Nc, α * b l ^ 2 * inPhase S l (r, x) := by
  have hd : deriv (fun t ↦ angularTilt S b α (r, t, x)) =
      fun t ↦ currentAt S b α r t x := funext fun t ↦ (angularTilt_deriv S b α r t x).deriv
  rw [tiltJet, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    hd, (currentAt_deriv S b α r x).deriv]

theorem diamagnetic_flat (x : Point (dim S)) :
    tiltJet (angularTilt S b α) 2 (0, x) = 2 * α * ∑ l, b l ^ 2 := by
  rw [diamagnetic_insertion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inPhase_flat]
  ring

end Components

/-! ## Strict positivity of the classical reading on every bounded cube

A nonnegative joint quadratic form alone gives the non-strict covariance
bound. To get strictness, separate one Gaussian variable. An even marginal
of a log-concave density is decreasing on the positive ray. Boundedness of
the current on the cube makes the decrease strict somewhere beyond the
sign change of the differentiated Gaussian. The argument also covers a
singular Hessian.
-/

namespace StrictVariance

open Aperanton.AnalyticHalfOfTheLawOfTheLogarithmOfTheOneLoopChargedPart4D
  (integral_sq_mul_exp_neg_mul_sq integrableOn_sq_mul_exp_neg_mul_sq)
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
  (neg_log_boxIterIntegral_midpoint_le)

theorem even_decreasing {g : ℝ → ℝ} (hc : Continuous g) (hp : ∀ t, 0 < g t)
    (he : ∀ t, g (-t) = g t)
    (hm : ∀ s t, -Real.log (g ((s + t) / 2)) ≤ (-Real.log (g s) + -Real.log (g t)) / 2)
    {x y : ℝ} (h : |x| ≤ |y|) : g y ≤ g x := by
  let a := |y|
  have ha : 0 ≤ a := abs_nonneg y
  have hx : x ∈ Set.Icc (-a) a := abs_le.mp h
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc (a := -a) (b := a)).exists_isMinOn
    ⟨x, hx⟩ hc.continuousOn
  have hya : g y = g a := by
    dsimp [a]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy, he]
  obtain ⟨b, hb, ht⟩ : ∃ b, g b = g y ∧ 2 * z - b ∈ Set.Icc (-a) a := by
    rcases le_total 0 z with h₀ | h₀
    · exact ⟨a, hya.symm, by constructor <;> linarith [hz.2]⟩
    · exact ⟨-a, (he a).trans hya.symm, by constructor <;> linarith [hz.1]⟩
  have hh := hm b (2 * z - b)
  rw [show (b + (2 * z - b)) / 2 = z by ring, hb] at hh
  have hl := Real.log_le_log (hp z) (hmin ht)
  apply le_trans _ (hmin hx)
  exact (Real.log_le_log_iff (hp y) (hp z)).mp (by linarith)

def hermite (z : ℝ) : ℝ := (2 * z ^ 2 - 1) * Real.exp (-1 * z ^ 2)

theorem hermite_continuous : Continuous hermite := by unfold hermite; fun_prop

theorem gaussian_second {b : ℝ} (hb : 0 < b) :
    (∫ z : ℝ, z ^ 2 * Real.exp (-b * z ^ 2)) =
      Real.sqrt (Real.pi / b) / (2 * b) := by
  have h := integral_comp_abs (f := fun z ↦ z ^ 2 * Real.exp (-b * z ^ 2))
  simp only [sq_abs, integral_sq_mul_exp_neg_mul_sq hb] at h
  rw [h, Real.sqrt_div Real.pi_pos.le]
  have hs := Real.sqrt_pos_of_pos hb
  field_simp
  ring

theorem gaussian_second_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℝ ↦ z ^ 2 * Real.exp (-b * z ^ 2)) := by
  by_contra h
  have hp : 0 < Real.sqrt (Real.pi / b) / (2 * b) := by positivity
  rw [← gaussian_second hb, integral_undef h] at hp
  exact lt_irrefl _ hp

theorem gaussian_first {b : ℝ} :
    (∫ z : ℝ, z * Real.exp (-b * z ^ 2)) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ ↦ t * Real.exp (-b * t ^ 2)) volume
  simp only [neg_sq, neg_mul, integral_neg] at h ⊢
  linarith only [h]

theorem hermite_int : Integrable hermite := by
  have h : hermite = fun z ↦
      2 * (z ^ 2 * Real.exp (-1 * z ^ 2)) - Real.exp (-1 * z ^ 2) := by
    funext z
    unfold hermite
    ring
  rw [h]
  exact ((gaussian_second_int zero_lt_one).const_mul _).sub (integrable_exp_neg_mul_sq zero_lt_one)

theorem hermite_zero : (∫ z : ℝ, hermite z) = 0 := by
  have h : hermite = fun z ↦
      2 * (z ^ 2 * Real.exp (-1 * z ^ 2)) - Real.exp (-1 * z ^ 2) := by
    funext z
    unfold hermite
    ring
  rw [h, integral_sub ((gaussian_second_int zero_lt_one).const_mul _)
    (integrable_exp_neg_mul_sq zero_lt_one), integral_const_mul, gaussian_second zero_lt_one,
    integral_gaussian]
  ring

theorem hermite_gaussian (j v : ℝ) :
    (∫ z : ℝ, hermite z * Real.exp (-(v + (z + j) ^ 2))) =
      Real.sqrt (Real.pi / 2) / 2 * ((j ^ 2 - 1) * Real.exp (-(v + j ^ 2 / 2))) := by
  have he (z : ℝ) :
      hermite (z + -(j / 2)) * Real.exp (-(v + (z + -(j / 2) + j) ^ 2)) =
      Real.exp (-(v + j ^ 2 / 2)) *
        (2 * (z ^ 2 * Real.exp (-2 * z ^ 2)) - (2 * j) * (z * Real.exp (-2 * z ^ 2)) +
          (j ^ 2 / 2 - 1) * Real.exp (-2 * z ^ 2)) := by
    rw [hermite, mul_assoc, ← Real.exp_add,
      show -1 * (z + -(j / 2)) ^ 2 + -(v + (z + -(j / 2) + j) ^ 2) =
        -(v + j ^ 2 / 2) + -2 * z ^ 2 by ring, Real.exp_add]
    ring
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hf := gaussian_second_int h₂
  have hg := integrable_mul_exp_neg_mul_sq h₂
  have hh := integrable_exp_neg_mul_sq h₂
  rw [← integral_add_right_eq_self (μ := volume)
    (fun z : ℝ ↦ hermite z * Real.exp (-(v + (z + j) ^ 2))) (-(j / 2))]
  simp only [he]
  have hu : Integrable (fun z : ℝ ↦
      2 * (z ^ 2 * Real.exp (-2 * z ^ 2)) - 2 * j * (z * Real.exp (-2 * z ^ 2))) :=
    (hf.const_mul 2).sub (hg.const_mul (2 * j))
  rw [integral_const_mul, integral_add hu (hh.const_mul _),
    integral_sub (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, gaussian_second h₂, gaussian_first, integral_gaussian]
  ring

theorem hermite_negative {g : ℝ → ℝ} (hc : Continuous g) (hp : ∀ t, 0 < g t)
    (he : ∀ t, g (-t) = g t)
    (hm : ∀ s t, -Real.log (g ((s + t) / 2)) ≤ (-Real.log (g s) + -Real.log (g t)) / 2)
    (hi : Integrable (fun z ↦ hermite z * g z))
    (ht : ∀ s, 0 ≤ s → ∃ z > s, g z < g s) :
    (∫ z : ℝ, hermite z * g z) < 0 := by
  let a := Real.sqrt (1 / 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hn (z : ℝ) : 0 ≤ hermite z * g a - hermite z * g z := by
    rw [← mul_sub, hermite]
    rcases le_total a |z| with h | h
    · have hh := even_decreasing hc hp he hm (x := a) (y := z) (by rwa [abs_of_nonneg ha])
      have hz := pow_le_pow_left₀ ha h 2
      rw [sq_abs] at hz
      exact mul_nonneg (mul_nonneg (by linarith only [ha₂, hz]) (Real.exp_pos _).le)
        (sub_nonneg.mpr hh)
    · have hh := even_decreasing hc hp he hm (x := z) (y := a) (by rwa [abs_of_nonneg ha])
      have hz := pow_le_pow_left₀ (abs_nonneg z) h 2
      rw [sq_abs] at hz
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ha₂, hz]) (Real.exp_pos _).le)
        (sub_nonpos.mpr hh)
  obtain ⟨z, hz, hgz⟩ := ht a ha
  have h₁ : 0 < hermite z * g a - hermite z * g z := by
    rw [← mul_sub, hermite]
    have h₂ := pow_lt_pow_left₀ hz ha (by decide : (2 : ℕ) ≠ 0)
    exact mul_pos (mul_pos (by linarith only [ha₂, h₂]) (Real.exp_pos _)) (sub_pos.mpr hgz)
  have h := integral_pos_of_integrable_nonneg_nonzero
    ((hermite_continuous.mul continuous_const).sub (hermite_continuous.mul hc))
    ((hermite_int.mul_const (g a)).sub hi) hn h₁.ne'
  change 0 < ∫ z : ℝ, hermite z * g a - hermite z * g z at h
  rw [integral_sub (hermite_int.mul_const _) hi, integral_mul_const, hermite_zero,
    zero_mul, zero_sub] at h
  exact neg_pos.mp h

variable {D : ℕ} {V J : Point D → ℝ} {R : ℝ}

def extended (V J : Point D → ℝ) (z : ℝ) (x : Point D) := V x + (z + J x) ^ 2

def marginal (R : ℝ) (V J : Point D → ℝ) (z : ℝ) :=
  boxIterIntegral D (-R) R (fun x ↦ Real.exp (-extended V J z x))

theorem extended_continuous (hv : Continuous V) (hj : Continuous J) (z : ℝ) :
    Continuous (extended V J z) :=
  hv.add ((continuous_const.add hj).pow 2)

theorem marginal_continuous (hr : 0 < R) (hv : ContDiff ℝ ∞ V) (hj : ContDiff ℝ ∞ J) :
    Continuous (marginal R V J) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Point D ↦ Real.exp (-extended V J p.1 p.2)) :=
    ((hv.comp contDiff_snd).add ((contDiff_fst.add (hj.comp contDiff_snd)).pow 2)).neg.exp
  exact (box_smooth hs hr).continuous

theorem marginal_pos (hr : 0 < R) (hv : Continuous V) (hj : Continuous J) (z : ℝ) :
    0 < marginal R V J z :=
  boxPartition_pos (by linarith : -R < R) (extended_continuous hv hj z)

theorem marginal_even (pv : ∀ x, V (-x) = V x) (pj : ∀ x, J (-x) = -J x) (z : ℝ) :
    marginal R V J (-z) = marginal R V J z := by
  rw [marginal, ← boxIterIntegral_neg_symm]
  simp only [marginal, extended, pv, pj, ← neg_add, neg_sq]

theorem marginal_midpoint (hr : 0 < R) (hv : Continuous V) (hj : Continuous J)
    (mv : ∀ x y, V (fun i ↦ (x i + y i) / 2) ≤ (V x + V y) / 2)
    (mj : ∀ x y, J (fun i ↦ (x i + y i) / 2) = (J x + J y) / 2)
    (s t : ℝ) :
    -Real.log (marginal R V J ((s + t) / 2)) ≤
      (-Real.log (marginal R V J s) + -Real.log (marginal R V J t)) / 2 := by
  have hc := extended_continuous hv hj
  have h := neg_log_boxIterIntegral_midpoint_le (by linarith : -R < R) D
    (hc s) (hc t) (hc ((s + t) / 2)) 0 (by
      intro x y _ _
      simp only [extended, mj]
      nlinarith only [mv x y, sq_nonneg (s + J x - (t + J y))])
  rwa [add_zero] at h

theorem marginal_drop (hr : 0 < R) (hv : Continuous V) (hj : Continuous J) (s : ℝ)
    (hs : 0 ≤ s) : ∃ z > s, marginal R V J z < marginal R V J s := by
  obtain ⟨M, hM⟩ := (isCompact_boxSet D (-R) R).exists_bound_of_continuousOn hj.continuousOn
  let z := s + 2 * |M| + 1
  have hz : s < z := by unfold z; linarith [abs_nonneg M]
  refine ⟨z, hz, ?_⟩
  let f := fun t x ↦ Real.exp (-extended V J t x)
  have hc (t : ℝ) : Continuous (f t) := (extended_continuous hv hj t).neg.rexp
  have hd : Continuous (fun x ↦ f s x - f z x) := (hc s).sub (hc z)
  have hp : 0 < boxIterIntegral D (-R) R (fun x ↦ f s x - f z x) := by
    refine boxIterIntegral_pos_of_continuous_pos (by linarith) _ hd fun x hx ↦ sub_pos.mpr ?_
    apply Real.exp_lt_exp.mpr
    have hJ : |J x| ≤ |M| := (hM x fun i _ ↦ hx i).trans (le_abs_self _)
    have h₁ : 0 < z + s + 2 * J x := by unfold z; linarith [(abs_le.mp hJ).1]
    unfold extended
    nlinarith only [mul_pos (sub_pos.mpr hz) h₁]
  have he := boxIterIntegral_add_cont (a := -R) (b := R) D hd (hc z)
  simp only [sub_add_cancel] at he
  change boxIterIntegral D (-R) R (f z) < boxIterIntegral D (-R) R (f s)
  linarith only [he, hp]

theorem weighted_marginal (hr : 0 < R) (hv : Continuous V) (hj : Continuous J) :
    Integrable (fun z ↦ hermite z * marginal R V J z) ∧
    (∫ z : ℝ, hermite z * marginal R V J z) =
      Real.sqrt (Real.pi / 2) / 2 *
        ∫ x in boxSet D (-R) R, (J x ^ 2 - 1) * Real.exp (-(V x + J x ^ 2 / 2)) := by
  let μ := (volume : Measure (Point D)).restrict (boxSet D (-R) R)
  let F : ℝ → Point D → ℝ := fun z x ↦ hermite z * Real.exp (-extended V J z x)
  have hc : Continuous (Function.uncurry F) :=
    (hermite_continuous.comp continuous_fst).mul
      ((hv.comp continuous_snd).add ((continuous_fst.add (hj.comp continuous_snd)).pow 2)).neg.rexp
  have hi : Integrable (fun x ↦ Real.exp (-V x)) μ :=
    hv.neg.rexp.continuousOn.integrableOn_compact (isCompact_boxSet _ _ _)
  have h : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (hermite_int.abs.mul_prod hi).mono' hc.aestronglyMeasurable (Eventually.of_forall ?_)
    intro p
    rw [Real.norm_eq_abs]
    change |hermite p.1 * Real.exp (-extended V J p.1 p.2)| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    exact neg_le_neg (le_add_of_nonneg_right (sq_nonneg _))
  have he : (fun z ↦ hermite z * marginal R V J z) = fun z ↦ ∫ x, F z x ∂μ := by
    funext z
    have hg : Continuous (fun x ↦ Real.exp (-extended V J z x)) :=
      (extended_continuous hv hj z).neg.rexp
    rw [marginal, boxIterIntegral_eq_setIntegral (by linarith : -R ≤ R) _ hg,
      ← integral_const_mul]
  rw [he]
  refine ⟨h.integral_prod_left, ?_⟩
  rw [integral_integral_swap h, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ hermite_gaussian (J x) (V x))

theorem square_lt_one (hr : 0 < R) (hv : ContDiff ℝ ∞ V) (hj : ContDiff ℝ ∞ J)
    (pv : ∀ x, V (-x) = V x) (pj : ∀ x, J (-x) = -J x)
    (mv : ∀ x y, V (fun i ↦ (x i + y i) / 2) ≤ (V x + V y) / 2)
    (mj : ∀ x y, J (fun i ↦ (x i + y i) / 2) = (J x + J y) / 2) :
    boxProbExpect D (-R) R (fun x ↦ V x + J x ^ 2 / 2) (fun x ↦ J x ^ 2) < 1 := by
  obtain ⟨hi, h⟩ := weighted_marginal hr hv.continuous hj.continuous
  have hs := hermite_negative (marginal_continuous hr hv hj)
    (marginal_pos hr hv.continuous hj.continuous) (marginal_even pv pj)
    (marginal_midpoint hr hv.continuous hj.continuous mv mj) hi
    (marginal_drop hr hv.continuous hj.continuous)
  rw [h] at hs
  have hneg := neg_of_mul_neg_right hs (by positivity)
  let W := fun x ↦ V x + J x ^ 2 / 2
  have hw : Continuous W := hv.continuous.add ((hj.continuous.pow 2).div_const 2)
  have hp := boxPartition_pos (by linarith : -R < R) hw
  have ha : Continuous (fun x ↦ Real.exp (-W x)) := hw.neg.rexp
  have hb : Continuous (fun x ↦ J x ^ 2 * Real.exp (-W x)) := (hj.continuous.pow 2).mul ha
  have hid (x : Point D) : (J x ^ 2 - 1) * Real.exp (-(V x + J x ^ 2 / 2)) =
      J x ^ 2 * Real.exp (-W x) - Real.exp (-W x) := by rw [sub_mul, one_mul]
  simp only [hid] at hneg
  have hK := isCompact_boxSet D (-R) R
  rw [integral_sub (hb.continuousOn.integrableOn_compact hK)
    (ha.continuousOn.integrableOn_compact hK)] at hneg
  rw [boxProbExpect, div_lt_one hp, boxIterIntegral_eq_setIntegral (by linarith : -R ≤ R) _ hb,
    boxIterIntegral_eq_setIntegral (by linarith : -R ≤ R) _ ha]
  exact sub_neg.mp hneg

open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D (boxProbExpect_const_mul)

theorem square_lt {H : Point D → ℝ} {C : ℝ} (hc : 0 < C) (hr : 0 < R)
    (hh : ContDiff ℝ ∞ H) (hj : ContDiff ℝ ∞ J)
    (ph : ∀ x, H (-x) = H x) (pj : ∀ x, J (-x) = -J x)
    (mh : ∀ x y, let v := fun u ↦ H u - J u ^ 2 / (2 * C)
      v (fun i ↦ (x i + y i) / 2) ≤ (v x + v y) / 2)
    (mj : ∀ x y, J (fun i ↦ (x i + y i) / 2) = (J x + J y) / 2) :
    boxProbExpect D (-R) R H (fun x ↦ J x ^ 2) < C := by
  let v := fun u ↦ H u - J u ^ 2 / (2 * C)
  let j := fun u ↦ J u / Real.sqrt C
  have hv : ContDiff ℝ ∞ v := hh.sub ((hj.pow 2).div_const _)
  have hs : ContDiff ℝ ∞ j := hj.div_const _
  have h₁ : ∀ x, v (-x) = v x := by simp only [v, ph, pj, neg_sq, implies_true]
  have h₂ : ∀ x, j (-x) = -j x := by simp only [j, pj, neg_div, implies_true]
  have h₃ : ∀ x y, j (fun i ↦ (x i + y i) / 2) = (j x + j y) / 2 := by
    intro x y
    unfold j
    rw [mj]
    ring
  have hsq (x : Point D) : j x ^ 2 = C⁻¹ * J x ^ 2 := by
    unfold j
    rw [div_pow, Real.sq_sqrt hc.le, div_eq_inv_mul]
  have he : (fun x ↦ v x + j x ^ 2 / 2) = H := by
    funext x
    unfold v
    rw [hsq]
    ring
  have h := square_lt_one hr hv hs h₁ h₂ mh h₃
  rw [he] at h
  simp only [hsq] at h
  rw [boxProbExpect_const_mul (φ := fun x ↦ J x ^ 2) hh.continuous
    (hj.continuous.pow 2), ← div_eq_inv_mul,
    div_lt_one hc] at h
  exact h

end StrictVariance

/-! ## The tangent form at a joint minimum -/

section Joint

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def hess (f : X → ℝ) := fderiv ℝ (fderiv ℝ f) 0

theorem hess_symmetric {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (u v : X) :
    hess f u v = hess f v u :=
  hf.contDiffAt.isSymmSndFDerivAt (by simp) u v

theorem radial_line {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (u : X) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (s • u)) (fderiv ℝ f (r • u) u) r := by
  have h : HasDerivAt (fun s : ℝ ↦ s • u) u r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const u
  exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r h

theorem hess_line {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (u v : X) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (s • u) v) (hess f u v) 0 := by
  have h : HasDerivAt (fun s : ℝ ↦ s • u) u 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hd := (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)
  have hc := ((hd _).hasFDerivAt.comp_hasDerivAt 0 h).clm_apply (hasDerivAt_const 0 v)
  simpa only [zero_smul, map_zero, add_zero, Function.comp_apply, hess] using hc

theorem hess_diagonal {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (u : X) :
    iteratedDeriv 2 (fun r : ℝ ↦ f (r • u)) 0 = hess f u u := by
  have hd : deriv (fun r : ℝ ↦ f (r • u)) = fun r : ℝ ↦ fderiv ℝ f (r • u) u :=
    funext fun r ↦ (radial_line hf u r).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd,
    (hess_line hf u u).deriv]

theorem minimum_second {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hm : IsLocalMin f 0) :
    0 ≤ iteratedDeriv 2 f 0 := by
  let g : ℝ × ℝ → ℝ := fun p ↦ f p.1
  have hg : ContDiff ℝ ∞ g := hf.comp contDiff_fst
  have h₁ : rate g (0, 0) = 0 := (rate_deriv hg 0 0).deriv.symm.trans hm.deriv_eq_zero
  have h₂ := slope_smooth (slope_smooth hg)
  have ht := (h₂.continuous.comp (continuous_id.prodMk
    (continuous_const (y := (0 : ℝ))))).continuousAt (x := 0)
  have hn : 0 ≤ slopeAtZero (slopeAtZero g) (0, 0) := by
    apply ge_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hm] with r hr h
    change 0 ≤ slopeAtZero (slopeAtZero g) (r, 0)
    rw [double_slope hg (show r ≠ 0 from hr), h₁, mul_zero, sub_zero]
    exact div_nonneg (sub_nonneg.mpr h) (sq_nonneg _)
  rw [← coefficient_zero (slopeAtZero (slopeAtZero g)) 0,
    coefficient_slope (slope_smooth hg), coefficient_slope hg] at hn
  change 0 ≤ iteratedDeriv 2 f 0 / ((2 : ℕ).factorial : ℝ) at hn
  norm_num [Nat.factorial] at hn
  linarith only [hn]

theorem hess_nonneg {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (hm : IsLocalMin f 0) (u : X) :
    0 ≤ hess f u u := by
  rw [← hess_diagonal hf]
  refine minimum_second (hf.comp (contDiff_id.smul contDiff_const)) ?_
  have ht : Tendsto (fun r : ℝ ↦ r • u) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ r • u) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto (0 : ℝ)
  filter_upwards [ht.eventually hm] with r hr
  simpa only [zero_smul] using hr

end Joint

section Elimination

variable {D : ℕ} {f : Family D} {H J : Point D → ℝ} {C : ℝ}

def pointMid (x y : Point D) : Point D := fun i ↦ (x i + y i) / 2

theorem mid_lift (x y : Point D) :
    ((0 : ℝ), pointMid x y) =
      (2 : ℝ)⁻¹ • (((0 : ℝ), x) + ((0 : ℝ), y)) := by
  ext i <;> simp [pointMid, div_eq_mul_inv, mul_comm, add_mul]

theorem mixed_mid (hj : ∀ x, J x = hess f (0, x) (1, 0)) (x y : Point D) :
    J (pointMid x y) = (J x + J y) / 2 := by
  rw [hj, hj x, hj y, mid_lift]
  simp only [map_smul, map_add, _root_.smul_apply, _root_.add_apply,
    smul_eq_mul]
  ring

theorem reduced_identity (hf : ContDiff ℝ ∞ f)
    (hh : ∀ x, H x = hess f (0, x) (0, x) / 2)
    (hj : ∀ x, J x = hess f (0, x) (1, 0)) (hc : C = hess f (1, 0) (1, 0))
    (hp : 0 < C) (x : Point D) :
    let u := ((0 : ℝ), x) - (J x / C) • ((1 : ℝ), (0 : Point D))
    H x - J x ^ 2 / (2 * C) = hess f u u / 2 := by
  intro u
  rw [hh]
  dsimp only [u]
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul, hess_symmetric hf (1, 0) (0, x), ← hj, ← hc]
  field_simp
  ring

theorem reduced_midpoint (hf : ContDiff ℝ ∞ f) (hm : IsLocalMin f 0)
    (hh : ∀ x, H x = hess f (0, x) (0, x) / 2)
    (hj : ∀ x, J x = hess f (0, x) (1, 0)) (hc : C = hess f (1, 0) (1, 0))
    (hp : 0 < C) (x y : Point D) :
    let v := fun u ↦ H u - J u ^ 2 / (2 * C)
    v (pointMid x y) ≤ (v x + v y) / 2 := by
  intro v
  have hv : 0 ≤ v (x - y) := by
    unfold v
    rw [reduced_identity hf hh hj hc hp]
    exact div_nonneg (hess_nonneg hf hm _) (by norm_num)
  have hv₂ : v (pointMid x y) = (v x + v y) / 2 - v (x - y) / 4 := by
    have hxy : ((0 : ℝ), x - y) = ((0 : ℝ), x) - ((0 : ℝ), y) := by
      simp [Prod.mk_sub_mk]
    unfold v
    simp only [hh, hj, hxy, mid_lift, map_sub, map_smul, map_add,
      _root_.sub_apply, _root_.smul_apply,
      _root_.add_apply, smul_eq_mul]
    ring
  rw [hv₂]
  exact sub_le_self _ (by positivity)

theorem joint_square_lt {R : ℝ} (hr : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hm : IsLocalMin f 0)
    (hs : ContDiff ℝ ∞ H) (ht : ContDiff ℝ ∞ J)
    (hh : ∀ x, H x = hess f (0, x) (0, x) / 2)
    (hj : ∀ x, J x = hess f (0, x) (1, 0)) (hc : C = hess f (1, 0) (1, 0))
    (hp : 0 < C) : boxProbExpect D (-R) R H (fun x ↦ J x ^ 2) < C := by
  have hneg (x : Point D) : ((0 : ℝ), -x) = -((0 : ℝ), x) := by simp
  exact StrictVariance.square_lt hp hr hs ht
    (fun x ↦ by rw [hh, hh x, hneg, map_neg, map_neg, _root_.neg_apply, neg_neg])
    (fun x ↦ by rw [hj, hj x, hneg, map_neg, _root_.neg_apply])
    (reduced_midpoint hf hm hh hj hc hp) (mixed_mid hj)

end Elimination

/-! ## The joint minimum for the fine and coarse Wilson variables -/

section FlatJoint

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (b : Link4D Nc → ℝ) (α : ℝ)

omit [∀ j, NeZero (Nc j)] in
theorem generator_scale (r : ℝ) (x : Point (dim S)) (e : Link4D N) :
    generator S (r • x) e = r • generator S x e := by
  have h (j : Fin 3) : coord S (r • x) e j = r * coord S x e j := by
    unfold coord
    split <;> simp
  have hu : charge S (r • x) e = (r : ℂ) * charge S x e := by
    simp only [charge, h, Complex.ofReal_mul]
    ring
  apply Subtype.ext
  change algebra _ _ = r • algebra _ _
  rw [hu, cartan, h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [algebra, Matrix.smul_apply, Complex.real_smul, cartan] <;> ring

omit [∀ j, NeZero (Nc j)] in
theorem scale_sample (r t : ℝ) (x : Point (dim S)) :
    sample S 0 (1, t, r • x) = sample S 0 (r, t, x) := by
  funext e
  change motion (generator S (r • x) e) 1 * _ = motion (generator S x e) r * _
  rw [generator_scale, motion, one_smul, motion]

def jointAction : Family (dim S) := fun p ↦ scaledWilson S 0 b α (1, p)

theorem joint_smooth : ContDiff ℝ ∞ (jointAction S b α) :=
  (scaledWilson_smooth S 0 b α).comp (contDiff_const.prodMk contDiff_id)

theorem joint_scale (r t : ℝ) (x : Point (dim S)) :
    jointAction S b α (t, r • x) = scaledWilson S 0 b α (r, t, x) := by
  have hs : field S 0 t (r • x) 1 = field S 0 t x r := scale_sample S r t x
  simp only [jointAction, scaledWilson, Pi.add_apply, actionProfile, action, hs,
    angularAction, radius, scale_sample]

theorem joint_tilt (r t : ℝ) (x : Point (dim S)) :
    jointAction S b α (t, r • x) =
      jointAction S b α (0, r • x) + angularTilt S b α (r, t, x) := by
  have hs : field S 0 t x r = field S 0 0 x r := frozen_sample S r t x
  rw [joint_scale, joint_scale]
  simp only [scaledWilson, Pi.add_apply, actionProfile, action, hs, angularTilt]
  ring

theorem joint_minimum {α : ℝ} (ha : 0 ≤ α) : IsLocalMin (jointAction S b α) 0 := by
  have h₀ : jointAction S b α 0 = 0 := by
    have hz := joint_scale S b α 0 0 0
    rw [zero_smul] at hz
    rw [show (0 : ℝ × Point (dim S)) = (0, 0) by rfl, hz]
    simp only [scaledWilson, Pi.add_apply, action_at_flat, angular_zero, zero_add]
  have hreg : ∀ᶠ p : ℝ × Point (dim S) in 𝓝 0, regular S 0 Nc (1, p) := by
    unfold regular
    refine eventually_all.mpr fun l ↦ ?_
    have hc : Continuous (fun p : ℝ × Point (dim S) ↦ pathSpread (sample S 0 (1, p)) l) :=
      (dispersion_smooth (sample_smooth S 0) l).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hz : pathSpread (sample S 0 (1, (0 : ℝ × Point (dim S)))) l < 1 / 2 := by
      have he := scale_sample S 0 0 0
      rw [zero_smul, sample_flat] at he
      change pathSpread (sample S 0 (1, 0, 0)) l < _
      rw [he, dispersion_eq, radius_at_one]
      norm_num
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with p hp
    change pathSpread (sample S 0 (1, p)) l < 1 / 2 at hp
    rw [dispersion_eq] at hp
    linarith only [hp]
  filter_upwards [hreg] with p hp
  change jointAction S b α 0 ≤ jointAction S b α p
  rw [h₀]
  exact add_nonneg (action_nonneg S 0 _) (angular_nonneg S 0 b ha hp)

theorem joint_fine (x : Point (dim S)) :
    vacuum S b α (0, x) = hess (jointAction S b α) (0, x) (0, x) / 2 := by
  have hz : vacuum S b α (0, x) = coefficient (scaledWilson S 0 b α) 2 (0, x) := by
    rw [scaledWilson_coeff S 0 b α (by decide)]
    change sharpProfile S 0 b α (0, 0, x) = sharpHessian S 0 b α (0, x)
    rw [← sharp_zero, coefficient_zero]
  have he : (fun r : ℝ ↦ jointAction S b α (r • ((0 : ℝ), x))) =
      fun r ↦ scaledWilson S 0 b α (r, 0, x) := by
    funext r
    change jointAction S b α (r • (0 : ℝ), r • x) = _
    rw [smul_zero, joint_scale]
  rw [hz, coefficient, ← hess_diagonal (joint_smooth S b α), he]
  norm_num [Nat.factorial]

theorem joint_mixed (x : Point (dim S)) :
    current (angularTilt S b α) (0, x) = hess (jointAction S b α) (0, x) (1, 0) := by
  have hs := joint_smooth S b α
  have he : (fun r : ℝ ↦ tiltJet (angularTilt S b α) 1 (r, x)) =
      fun r : ℝ ↦ fderiv ℝ (jointAction S b α) (r • ((0 : ℝ), x)) (1, 0) := by
    funext r
    have hx : r • ((0 : ℝ), x) = ((0 : ℝ), r • x) := by simp
    have hd := (rate_deriv hs 0 (r • x)).deriv
    have h : (fun t ↦ angularTilt S b α (r, t, x)) =
        fun t ↦ -jointAction S b α (0, r • x) + jointAction S b α (t, r • x) := by
      funext t
      rw [joint_tilt S b α r t]
      ring
    rw [hx, tiltJet, h, iteratedDeriv_const_add (by decide : 0 < 1), iteratedDeriv_one, hd]
    rfl
  rw [current, slope_zero, ← (rate_deriv (tiltJet_smooth (angularTilt_smooth S b α) 1) 0 x).deriv,
    he, (hess_line hs (0, x) (1, 0)).deriv]

theorem joint_coarse :
    2 * α * ∑ l, b l ^ 2 = hess (jointAction S b α) (1, 0) (1, 0) := by
  have he : (fun r : ℝ ↦ jointAction S b α (r • ((1 : ℝ), (0 : Point (dim S))))) =
      fun r ↦ jointAction S b α (0, 0) + angularTilt S b α (0, r, 0) := by
    funext r
    have hh := joint_tilt S b α 0 r 0
    rw [zero_smul] at hh
    simpa using hh
  rw [← hess_diagonal (joint_smooth S b α), he, iteratedDeriv_const_add (by decide : 0 < 2)]
  exact (diamagnetic_flat S b α 0).symm

end FlatJoint

section FirstTerm

open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D (boxProbExpect_const)

variable {D : ℕ} {R C : ℝ} {f E : Family D} {A : Profile D → ℝ}

theorem first_loop (hr : 0 < R) (he : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ A) :
    loopContraction R E A 0 = stiffness R E A 0 := by
  rw [← stiffness_contraction hr he ha, iteratedDeriv_zero]
  simp

theorem stiffness_positive (hr : 0 < R) (he : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ A)
    (hf : ContDiff ℝ ∞ f) (hm : IsLocalMin f 0)
    (hh : ∀ x, E (0, x) = hess f (0, x) (0, x) / 2)
    (hj : ∀ x, current A (0, x) = hess f (0, x) (1, 0))
    (hd : ∀ x, tiltJet A 2 (0, x) = C)
    (hc : C = hess f (1, 0) (1, 0)) (hp : 0 < C) :
    0 < loopContraction R E A 0 ∧
      loopContraction R E A 0 = C -
        boxProbExpect D (-R) R (fun x ↦ E (0, x)) (fun x ↦ current A (0, x) ^ 2) := by
  have hs := smooth_slice he 0
  have ht := smooth_slice (current_smooth ha) 0
  have hv := joint_square_lt hr hf hm hs ht hh hj hc hp
  have hneg (x : Point D) : ((0 : ℝ), -x) = -((0 : ℝ), x) := by simp
  have h₁ : mean R E (current A) 0 = 0 := by
    refine boxProbExpect_even_odd_eq_zero R hs.continuous ht.continuous ?_ ?_
    · intro x
      rw [hh, hh x, hneg, map_neg, map_neg, _root_.neg_apply, neg_neg]
    · intro x
      rw [hj, hj x, hneg, map_neg, _root_.neg_apply]
  have h₂ : mean R E (tiltJet A 2) 0 = C := by
    rw [mean, funext hd]
    exact boxProbExpect_const (by linarith) hs.continuous _
  rw [first_loop hr he ha, stiffness, h₁, h₂, zero_mul, add_zero]
  simpa only [mean, Pi.mul_apply, sq] using And.intro (sub_pos.mpr hv)
    (rfl : C - boxProbExpect D (-R) R (fun x ↦ E (0, x)) (fun x ↦ current A (0, x) ^ 2) = _)

end FirstTerm

theorem wilson_classical_positive {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)]
    [∀ j, NeZero (Nc j)] (S : Finset (Link4D N)) {b : Link4D Nc → ℝ} (hb : b ≠ 0)
    {α R : ℝ} (ha : 0 < α) (hr : 0 < R) :
    0 < wilsonLoopCoefficient S b α R 0 ∧
    wilsonLoopCoefficient S b α R 0 = 2 * α * ∑ l, b l ^ 2 -
      boxProbExpect (dim S) (-R) R (fun x ↦ vacuum S b α (0, x))
        (fun x ↦ current (angularTilt S b α) (0, x) ^ 2) := by
  have hp : 0 < ∑ l, b l ^ 2 := by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hb
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨l, Finset.mem_univ _, sq_pos_of_ne_zero hl⟩
  exact stiffness_positive hr (sharpVacuum_smooth S b ha) (angularTilt_smooth S b α)
    (joint_smooth S b α) (joint_minimum S b ha.le) (joint_fine S b α) (joint_mixed S b α)
    (diamagnetic_flat S b α) (joint_coarse S b α) (by positivity)

/-! ## Reading and matching the two curvatures

Use the actual classical response as the unit on each cube. The derivative
of the resulting reading tends to one. In particular a matched coupling
is determined uniquely on a terminal ray, independently of the behavior
of the reading at moderate coupling.
-/

theorem stepSize_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt stepSize (-stepSize y / (2 * y)) y := by
  have h := ((hasDerivAt_id' y).sqrt hy.ne').inv (Real.sqrt_pos_of_pos hy).ne'
  refine h.congr_deriv ?_
  have hs := Real.sqrt_pos_of_pos hy
  unfold stepSize
  rw [Real.sq_sqrt hy.le]
  field_simp

theorem reading_increasing {G L : ℝ → ℝ} (hl : ContDiff ℝ ∞ L) (h₀ : L 0 = 1)
    (hg : ∀ᶠ y in atTop, G y = y * L (stepSize y)) :
    ∃ K > 0, StrictMonoOn G (Set.Ici K) ∧ ContinuousOn G (Set.Ici K) := by
  have hc : Continuous (deriv L) := (contDiff_one_iff_deriv.mp (contDiff_infty.mp hl 1)).2
  have ht : Tendsto (fun y ↦ L (stepSize y) - stepSize y / 2 * deriv L (stepSize y))
      atTop (𝓝 1) := by
    have h := (hl.continuous.continuousAt.tendsto.comp stepSize_limit).sub
      ((stepSize_limit.div_const 2).mul (hc.continuousAt.tendsto.comp stepSize_limit))
    simpa only [Function.comp_def, h₀, zero_div, zero_mul, sub_zero] using h
  obtain ⟨k, hk⟩ := eventually_atTop.mp hg
  have hp := ht.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hp.and (eventually_gt_atTop k)).and
    (eventually_gt_atTop 0))
  have hd (y : ℝ) (hy : y ∈ Set.Ici K) :
      HasDerivAt G (L (stepSize y) - stepSize y / 2 * deriv L (stepSize y)) y := by
    have hy₀ := (hK y hy).2
    have he : G =ᶠ[𝓝 y] fun u ↦ u * L (stepSize u) := by
      filter_upwards [lt_mem_nhds (hK y hy).1.2] with u hu
      exact hk u (le_of_lt hu)
    have h := (hasDerivAt_id' y).mul
      (((hl.differentiable (by simp)) _).hasDerivAt.comp y (stepSize_deriv hy₀))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq he
    dsimp only [Function.comp_apply]
    field_simp
    ring
  have hcont : ContinuousOn G (Set.Ici K) :=
    fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt
  refine ⟨K, (hK K le_rfl).2, strictMonoOn_of_deriv_pos (convex_Ici K) hcont ?_, hcont⟩
  intro y hy
  have h := interior_subset hy
  rw [(hd y h).deriv]
  exact (hK y h).1.1

section Matching

def readsThroughTwoLoops (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in atTop, |F y - y - a - b / y| ≤ M / y ^ 2

theorem controlled_offset {x a b M y : ℝ} (hy : 1 ≤ y) (hm : 0 ≤ M)
    (h : |x - y - a - b / y| ≤ M / y ^ 2) :
    |x - y| ≤ M + |a| + |b| := by
  have h₀ : 0 < y := zero_lt_one.trans_le hy
  have h₁ := h.trans (div_le_self hm (one_le_pow₀ hy))
  have h₂ : |b / y| ≤ |b| := by
    rw [abs_div, abs_of_pos h₀]
    exact div_le_self (abs_nonneg _) hy
  rcases abs_le.mp h₁ with ⟨hl, hu⟩
  rcases abs_le.mp h₂ with ⟨hbl, hbu⟩
  exact abs_le.mpr ⟨by linarith only [hl, hbl, neg_abs_le a],
    by linarith only [hu, hbu, le_abs_self a]⟩

theorem matching_error {x y z a b c d M N D : ℝ} (hy : 0 < y) (hz : y / 2 ≤ z)
    (hn : 0 ≤ N) (he : |x - y - a - b / y| ≤ M / y ^ 2)
    (hf : |x - z - c - d / z| ≤ N / z ^ 2) (hd : |z - y| ≤ D) :
    |z - y - (a - c) - (b - d) / y| ≤ (M + 4 * N + 2 * |d| * D) / y ^ 2 := by
  have hz₀ : 0 < z := by linarith
  have hb : N / z ^ 2 ≤ (4 * N) / y ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hl := pow_le_pow_left₀ (by positivity) hz 2
    nlinarith only [mul_le_mul_of_nonneg_left hl hn]
  have hδ : |d * (z - y) / (z * y)| ≤ 2 * |d| * D / y ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hz₀ hy),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have ht : 0 ≤ D := (abs_nonneg _).trans hd
    calc
      _ ≤ |d| * D * y ^ 2 := by gcongr
      _ ≤ _ := by
        have hu : y ^ 2 ≤ 2 * (z * y) := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (abs_nonneg d) ht)]
  have h :
      z - y - (a - c) - (b - d) / y =
        (x - y - a - b / y) - (x - z - c - d / z) + d * (z - y) / (z * y) := by
    field_simp
    ring
  rw [h, add_div, add_div]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add he (hf.trans hb))) hδ)

theorem match_readings {F G : ℝ → ℝ} {a b c d : ℝ}
    (hf : readsThroughTwoLoops F a b) (hg : readsThroughTwoLoops G c d)
    (hs : ∃ K > 0, StrictMonoOn G (Set.Ici K) ∧ ContinuousOn G (Set.Ici K)) :
    ∃ K D : ℝ, 0 < K ∧ 0 ≤ D ∧ ∀ᶠ y in atTop,
      (∃! z, K ≤ z ∧ G z = F y) ∧
      ∀ z, K ≤ z → G z = F y →
        |z - y - (a - c) - (b - d) / y| ≤ D / y ^ 2 := by
  obtain ⟨M, hm, hM⟩ := hf
  obtain ⟨N, hn, hN⟩ := hg
  obtain ⟨K, hk, hmono, hcont⟩ := hs
  obtain ⟨L, hl⟩ := eventually_atTop.mp (hN.and (eventually_ge_atTop 1))
  let A := M + |a| + |b|
  let B := N + |c| + |d|
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨K, M + 4 * N + 2 * |d| * (A + B), hk, by positivity, ?_⟩
  filter_upwards [hM, eventually_ge_atTop 1, eventually_ge_atTop (2 * L),
    eventually_ge_atTop (2 * K), eventually_ge_atTop (2 * (A + B))] with y hy hy₁ hL hK hy₂
  have hp : 0 < y := zero_lt_one.trans_le hy₁
  have h₀ : |F y - y| ≤ A := controlled_offset hy₁ hm hy
  have h₁ (z : ℝ) (hz : y / 2 ≤ z) : |G z - z| ≤ B := by
    obtain ⟨h₃, h₄⟩ := hl z (by linarith)
    exact controlled_offset h₄ hn h₃
  have hlow : K ≤ y / 2 := by linarith
  have hupp : y / 2 ≤ 2 * y := by linarith
  have ht : F y ∈ Set.Icc (G (y / 2)) (G (2 * y)) := by
    constructor
    · linarith only [(abs_le.mp h₀).1, (abs_le.mp (h₁ _ le_rfl)).2, hy₂]
    · linarith only [(abs_le.mp h₀).2, (abs_le.mp (h₁ _ hupp)).1, hy₂, hp]
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc hupp
    (hcont.mono (fun _ h ↦ hlow.trans h.1)) ht
  have hzK := hlow.trans hz.1
  have hu (w : ℝ) (hw : K ≤ w) (hw' : G w = F y) : w = z :=
    hmono.injOn hw hzK (hw'.trans hz'.symm)
  refine ⟨⟨z, ⟨hzK, hz'⟩, fun w hw ↦ hu w hw.1 hw.2⟩, fun w hw hw' ↦ ?_⟩
  rw [hu w hw hw']
  have hδ : |z - y| ≤ A + B := by
    rw [← sub_sub_sub_cancel_left y z (F y)]
    exact (abs_sub _ _).trans (add_le_add h₀ (by rw [← hz']; exact h₁ z hz.1))
  exact matching_error hp hz.1 hn hy (by rw [← hz']; exact (hl z (by linarith [hz.1])).1) hδ

end Matching

section WilsonReading

variable {N Nc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    (S : Finset (Link4D N)) (b : Link4D Nc → ℝ) (α R : ℝ)

def wilsonReading (y : ℝ) :=
  iteratedDeriv 2 (chartAction S b α R y) 0 / wilsonLoopCoefficient S b α R 0

def normalizedLoop (n : ℕ) :=
  wilsonLoopCoefficient S b α R n / wilsonLoopCoefficient S b α R 0

theorem wilson_reading {b : Link4D Nc → ℝ} (hb : b ≠ 0) {α R : ℝ}
    (ha : 0 < α) (hr : 0 < R) :
    readsThroughTwoLoops (wilsonReading S b α R) (normalizedLoop S b α R 1)
      (normalizedLoop S b α R 2) := by
  obtain ⟨M, K, hm, _, h⟩ := unforced_two_loop S b hr ha
  have hp := (wilson_classical_positive S hb ha hr).1
  refine ⟨M / wilsonLoopCoefficient S b α R 0, div_nonneg hm hp.le, ?_⟩
  filter_upwards [eventually_ge_atTop K] with y hy
  have hi := div_le_div_of_nonneg_right (h y hy) hp.le
  rw [← abs_of_pos hp, ← abs_div, abs_of_pos hp] at hi
  unfold wilsonReading normalizedLoop
  convert hi using 1
  · congr 1
    rw [sub_div, sub_div, sub_div, mul_div_cancel_right₀ _ hp.ne', div_right_comm]
  · rw [div_right_comm]

theorem wilson_reading_increasing {b : Link4D Nc → ℝ} (hb : b ≠ 0) {α R : ℝ}
    (ha : 0 < α) (hr : 0 < R) :
    ∃ K > 0, StrictMonoOn (wilsonReading S b α R) (Set.Ici K) ∧
      ContinuousOn (wilsonReading S b α R) (Set.Ici K) := by
  let L := stiffness R (vacuum S b α) (angularTilt S b α)
  have he := sharpVacuum_smooth S b ha
  have ht := angularTilt_smooth S b α
  have hp := (wilson_classical_positive S hb ha hr).1
  have h₀ : wilsonLoopCoefficient S b α R 0 = L 0 := first_loop hr he ht
  refine reading_increasing ((stiffness_smooth hr he ht).div_const
    (wilsonLoopCoefficient S b α R 0)) ?_ ?_
  · change L 0 / _ = 1
    rw [← h₀, div_self hp.ne']
  · obtain ⟨K, _, hK⟩ := chartAction_response S b hr ha
    filter_upwards [eventually_ge_atTop K] with y hy
    rw [wilsonReading, hK y hy, mul_div_assoc]

end WilsonReading

theorem wilson_matching {N Nc M Mc : Fin 4 → ℕ} [∀ j, NeZero (N j)] [∀ j, NeZero (Nc j)]
    [∀ j, NeZero (M j)] [∀ j, NeZero (Mc j)]
    (S : Finset (Link4D N)) (T : Finset (Link4D M))
    {b : Link4D Nc → ℝ} {c : Link4D Mc → ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    {α β R P : ℝ} (ha : 0 < α) (hβ : 0 < β) (hr : 0 < R) (hp : 0 < P) :
    let shift := fun n ↦ normalizedLoop S b α R n - normalizedLoop T c β P n
    ∃ K D : ℝ, 0 < K ∧ 0 ≤ D ∧ ∀ᶠ y in atTop,
      (∃! z, K ≤ z ∧ wilsonReading T c β P z = wilsonReading S b α R y) ∧
      ∀ z, K ≤ z → wilsonReading T c β P z = wilsonReading S b α R y →
        |z - y - shift 1 - shift 2 / y| ≤ D / y ^ 2 :=
  match_readings (wilson_reading S hb ha hr) (wilson_reading T hc hβ hp)
    (wilson_reading_increasing T hc hβ hp)

/-! ## The cosine probe at consecutive periodic sides -/

theorem cosine_target (N : Fin 4 → ℕ) (t : ℝ) :
    target (linkAngle N 1) t = background N t := by
  funext e
  rw [target, angle_background]
  congr 1
  unfold linkAngle
  split <;> ring

theorem cosine_nonzero (N : Fin 4 → ℕ) : linkAngle N 1 ≠ 0 := by
  intro h
  have he := congrFun h ((0 : Site4D N), 1)
  norm_num [linkAngle, mode, OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D.cs] at he

abbrev side (n : ℕ) : Fin 4 → ℕ := fun _ ↦ n

def waveReading (n : ℕ) [NeZero n] (α R : ℝ) :=
  wilsonReading (tree (side n) (side (2 * n))) (linkAngle (side n) 1) α R

def waveLoop (n : ℕ) [NeZero n] (α R : ℝ) :=
  normalizedLoop (tree (side n) (side (2 * n))) (linkAngle (side n) 1) α R

def upward (n : ℕ) [NeZero n] (α R : ℝ) (j : ℕ) :=
  waveLoop n α R j - waveLoop (2 * n) α R j

theorem wave_matching (n : ℕ) [NeZero n] {α R : ℝ} (ha : 0 < α) (hr : 0 < R) :
    ∃ K D : ℝ, 0 < K ∧ 0 ≤ D ∧ ∀ᶠ y in atTop,
      (∃! z, K ≤ z ∧ waveReading (2 * n) α R z = waveReading n α R y) ∧
      ∀ z, K ≤ z → waveReading (2 * n) α R z = waveReading n α R y →
        |z - y - upward n α R 1 - upward n α R 2 / y| ≤ D / y ^ 2 :=
  wilson_matching (tree (side n) (side (2 * n))) (tree (side (2 * n)) (side (2 * (2 * n))))
    (cosine_nonzero _) (cosine_nonzero _) ha ha hr hr

theorem wave_match_limit (n : ℕ) [NeZero n] {α R : ℝ} (ha : 0 < α) (hr : 0 < R) :
    ∃ z : ℝ → ℝ, (∀ᶠ y in atTop, waveReading (2 * n) α R (z y) = waveReading n α R y) ∧
      Tendsto (fun y ↦ z y - y) atTop (𝓝 (upward n α R 1)) ∧
      Tendsto (fun y ↦ y * (z y - y - upward n α R 1)) atTop (𝓝 (upward n α R 2)) := by
  classical
  obtain ⟨K, D, _, _, h⟩ := wave_matching n ha hr
  let P := fun y z ↦ K ≤ z ∧ waveReading (2 * n) α R z = waveReading n α R y
  let z := fun y ↦ if h : ∃ u, P y u then h.choose else y
  have hz : ∀ᶠ y in atTop, P y (z y) := by
    filter_upwards [h] with y hy
    have he : ∃ u, P y u := hy.1.exists
    rw [show z y = he.choose from dite_eq_left he]
    exact he.choose_spec
  let a := upward n α R 1
  let b := upward n α R 2
  have hb : Tendsto (fun y ↦ y * (z y - y - a)) atTop (𝓝 b) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h, hz, eventually_gt_atTop (D / ε), eventually_gt_atTop (0 : ℝ)]
      with y hy hp hd hy₀
    have he : |z y - y - a - b / y| ≤ D / y ^ 2 := hy.2 (z y) hp.1 hp.2
    rw [Real.dist_eq, show y * (z y - y - a) - b = y * (z y - y - a - b / y) by
      rw [mul_sub y _ (b / y), mul_div_cancel₀ _ hy₀.ne'], abs_mul, abs_of_pos hy₀]
    refine (mul_le_mul_of_nonneg_left he hy₀.le).trans_lt ?_
    rw [show y * (D / y ^ 2) = D / y by field_simp, div_lt_iff₀ hy₀, mul_comm]
    exact (div_lt_iff₀ hε).mp hd
  refine ⟨z, hz.mono (fun _ h ↦ h.2), ?_, hb⟩
  have ht := (hb.mul tendsto_inv_atTop_zero).add (tendsto_const_nhds (x := a))
  rw [mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  change y * (z y - y - a) * y⁻¹ + a = z y - y
  rw [mul_comm y _, mul_assoc, mul_inv_cancel₀ hy.ne', mul_one, sub_add_cancel]

end
end Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D
