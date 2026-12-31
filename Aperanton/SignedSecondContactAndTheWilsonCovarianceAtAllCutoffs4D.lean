/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondContactOfTheWilsonTransferDerivative4D
import Aperanton.ExcitedRowsAndDiagonalEnergyDifferencesOfTheWilsonTransfer4D

/-!
# The signed second contact in the Wilson covariance

A second derivative on a single step need not be a positive matrix.
Shifting by a multiple of the unperturbed transfer leaves the signed
comparison unchanged. In the term with one intermediate eigenvalue,
split at twice the energy of the row. On the upper part the opposite
row pays a geometric factor. No eigenvalue is inverted.
-/
namespace Aperanton.WilsonHessian

set_option autoImplicit false
noncomputable section
open Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.SliceTransferDeriv4D
open Aperanton.WilsonRows Aperanton.WilsonEnergy
open private row_moment row_square sum_defect cut from
  Aperanton.ExcitedRowsAndDiagonalEnergyDifferencesOfTheWilsonTransfer4D

section Contact
variable {I : Type*} [Fintype I]

private theorem turn {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {n : ℕ} (hn : 1 ≤ n) (h : x ^ n ≤ z) :
    (z - x ^ n) * x ^ (n - 1) * y ≤
      2 * ((z - x ^ n) * x ^ n) + z / 2 ^ (n - 1) * y ^ n := by
  have hz := (pow_nonneg hx n).trans h
  have hδ := sub_nonneg.mpr h
  have hn' : n - 1 + 1 = n := by omega
  rcases le_total y (2 * x) with h'|h'
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine (mul_le_mul_of_nonneg_left h' (mul_nonneg hδ (pow_nonneg hx (n - 1)))).trans_eq ?_
    rw [mul_assoc (z - _), mul_left_comm (x ^ (n - 1)) (2 : ℝ), ← pow_succ, hn']
    ring
  · apply le_add_of_nonneg_of_le (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' (n - 1)) hy
    rw [mul_pow, ← pow_succ, hn'] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul (sub_le_self z (pow_nonneg hx n)) h1 (by positivity) hz
    refine le_trans (le_of_eq ?_) h2
    ring

private theorem middle {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (h : ∀ i, x i ^ n ≤ z)
    (D : Matrix I I ℝ) (hD : Dᵀ = D) (v : I → ℝ) (hv : ∀ i, (∑ j, D i j ^ 2) = v i) :
    (∑ i, (z - x i ^ n) * x i ^ (n - 1) * (∑ j, x j * D i j ^ 2)) ≤
      2 * (∑ i, (z - x i ^ n) * x i ^ n * v i) +
        z / 2 ^ (n - 1) * ∑ i, x i ^ n * v i := by
  calc
    _ ≤ ∑ i, ∑ j, (2 * ((z - x i ^ n) * x i ^ n * D i j ^ 2) +
        z / 2 ^ (n - 1) * (x j ^ n * D j i ^ 2)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have he : D j i = D i j := congrArg (fun V : Matrix I I ℝ ↦ V i j) hD
      rw [he]
      linarith only [mul_le_mul_of_nonneg_right (turn (hx i) (hx j) hn (h i)) (sq_nonneg (D i j))]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · simp only [← Finset.mul_sum, hv]
      · rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hv]

private theorem signed_real {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {n : ℕ} (hn : 1 ≤ n)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    (hwz : w ≤ z ^ 2) {s : ℝ} (C : I → ℝ) (hC : ∀ i, -s ^ 2 * x i ≤ C i) :
    (∑ i, x i ^ (n - 1) * C i) / z - (∑ i, x i ^ (2 * n - 1) * C i) / w ≤
      (∑ i, (z - x i ^ n) * x i ^ (n - 1) * (C i + s ^ 2 * x i)) / z ^ 2 := by
  let F (i : I) := C i + s ^ 2 * x i
  have he (p : ℕ) (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a) (ha' : a = ∑ i, x i ^ p) :
      (∑ i, x i ^ (p - 1) * F i) / a = (∑ i, x i ^ (p - 1) * C i) / a + s ^ 2 := by
    have hh (i : I) : x i ^ (p - 1) * F i =
        x i ^ (p - 1) * C i + s ^ 2 * x i ^ p := by
      unfold F
      rw [mul_add, mul_left_comm _ (s ^ 2), ← pow_succ, Nat.sub_add_cancel hp]
    simp_rw [hh]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ha', add_div, mul_div_cancel_right₀ _ ha.ne']
  rw [← add_sub_add_right_eq_sub _ _ (s ^ 2), ← he n hn hz hZ, ← he (2 * n) (by omega) hw hW]
  have hf (i : I) : 0 ≤ F i := by unfold F; linarith only [hC i]
  refine (sub_le_sub_left (div_le_div_of_nonneg_left (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (pow_nonneg (hx i) (2 * n - 1)) (hf i)) hw hwz) _).trans_eq ?_
  rw [show (∑ i, x i ^ (n - 1) * F i) / z =
    (∑ i, x i ^ (n - 1) * F i) * z / z ^ 2 by field_simp,
    ← sub_div,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine congrArg (fun v : ℝ ↦ v / z ^ 2) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [show 2 * n - 1 = n + (n - 1) by omega, pow_add]
  unfold F
  ring


private theorem second_cost {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {n : ℕ} (hn : 1 ≤ n)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    (hwz : w ≤ z ^ 2) {s : ℝ} (C : I → ℝ) (hC : ∀ i, -s ^ 2 * x i ≤ C i)
    (D : Matrix I I ℝ) (hD : Dᵀ = D) (v : I → ℝ) (hv : ∀ i, (∑ j, D i j ^ 2) = v i)
    (hup : ∀ i, C i ≤ (2 * s ^ 2 + s) * x i +
      3 / 2 * (∑ j, x j * D i j ^ 2) + x i / 2 * v i)
    {b : ℝ} (hb : 0 < b)
    (hm : (∑ i, x i ^ n * v i ^ (n + 1)) ≤ b ^ (2 * (n + 1)) * z)
    (hl : (∑ i, x i ^ n * v i) ≤ b ^ 2 * z) :
    (∑ i, x i ^ (n - 1) * C i) / z - (∑ i, x i ^ (2 * n - 1) * C i) / w ≤
      ((z ^ 2 - w) * (3 * s ^ 2 + s + 14 * b ^ 2) +
       7 * (z ^ 2 * b ^ 2 / 2 ^ n)) / z ^ 2 := by
  have h (i : I) : x i ^ n ≤ z :=
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx j) n) (Finset.mem_univ i)).trans_eq hZ.symm
  have hpos (i : I) : 0 ≤ v i := (hv i) ▸ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hd := sum_defect hZ hW
  have hsum : (∑ i, (z - x i ^ n) * x i ^ n * v i) ≤
      (z ^ 2 - w) * (4 * b ^ 2) + z ^ 2 * b ^ 2 / 2 ^ n := by
    calc
      _ ≤ ∑ i, ((z - x i ^ n) * x i ^ n * (4 * b ^ 2) +
          z * (x i ^ n * v i ^ (n + 1)) / (4 * b ^ 2) ^ n) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have ha := pow_nonneg (hx i) n
        have h1 := mul_le_mul_of_nonneg_left (cut (hpos i) hb n)
          (mul_nonneg (sub_nonneg.mpr (h i)) ha)
        have h2 := mul_nonneg ha (mul_nonneg ha
          (div_nonneg (pow_nonneg (hpos i) (n + 1)) (by positivity : 0 ≤ (4 * b ^ 2) ^ n)))
        rw [mul_div_assoc, mul_div_assoc (x i ^ n)]
        linarith only [h1,h2]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hd, ← Finset.sum_div, ← Finset.mul_sum]
        refine add_le_add le_rfl ((div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm hz.le) (by positivity : 0 ≤ (4 * b ^ 2)^n)).trans ?_)
        apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4) n))
        rw [mul_pow,pow_mul,pow_succ]
        exact le_of_eq (by field_simp)
  have hmid := middle hx hn h D hD v hv
  have hlast : z / 2 ^ (n - 1) * (∑ i, x i ^ n * v i) ≤ 2 * (z ^ 2 * b ^ 2 / 2 ^ n) := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ z / 2 ^ (n - 1))).trans_eq ?_
    rw [show (2:ℝ) ^ n = 2 ^ (n - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hn]]
    field_simp
  refine (signed_real hx hn hz hw hZ hW hwz C hC).trans
    (div_le_div_of_nonneg_right ?_ (sq_nonneg z))
  calc
    _ ≤ ∑ i, ((z - x i ^ n) * x i ^ n * (3 * s ^ 2 + s) +
        3 / 2 * ((z - x i ^ n) * x i ^ (n - 1) * (∑ j, x j * D i j ^ 2)) +
        1 / 2 * ((z - x i ^ n) * x i ^ n * v i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have he : x i ^ (n - 1) * x i = x i ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      have hu := mul_le_mul_of_nonneg_left (hup i)
        (mul_nonneg (sub_nonneg.mpr (h i)) (pow_nonneg (hx i) (n - 1)))
      linarith only [hu, congrArg (fun t : ℝ ↦ (z - x i ^ n) * t *
        (3 * s ^ 2 + s + 1 / 2 * v i)) he]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hd,
        ← Finset.mul_sum,← Finset.mul_sum]
      linarith only [hsum,hmid,hlast,show 0 ≤ z ^ 2 * b ^ 2 / 2 ^ n by positivity]

end Contact

section Derivatives
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem mean_derivative {A B : ℝ → Matrix I I ℝ} {C : Matrix I I ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (B 0 i j) 0)
    (hB : ∀ i j, HasDerivAt (fun t ↦ B t i j) (C i j) 0)
    (k : ℕ) (hz : (A 0 ^ k).trace ≠ 0) :
    HasDerivAt (fun t ↦ (B t * A t ^ (k - 1)).trace / (A t ^ k).trace)
      ((C * A 0 ^ (k - 1)).trace / (A 0 ^ k).trace +
        ((B 0 * powDeriv (A 0) (B 0) (k - 1)).trace / (A 0 ^ k).trace -
          (k : ℝ) * ((B 0 * A 0 ^ (k - 1)).trace / (A 0 ^ k).trace) ^ 2)) 0 := by
  have h₀ : HasDerivAt (fun t ↦ (B t * A t ^ (k - 1)).trace)
      (C * A 0 ^ (k - 1) + B 0 * powDeriv (A 0) (B 0) (k - 1)).trace 0 :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_mul_entry hB (hasDerivAt_pow_entry hA (k - 1)) i i
  refine (h₀.div (hasDerivAt_trace_pow hA k) hz).congr_deriv ?_
  rw [Matrix.trace_add]
  field_simp
  ring

/-- Entrywise first and second variations suffice for the second variation
of the comparison, also at a spectral crossing. -/
theorem second_trace {A B : ℝ → Matrix I I ℝ} {C : Matrix I I ℝ}
    (hA : ∀ t i j, HasDerivAt (fun r ↦ A r i j) (B t i j) t)
    (hB : ∀ i j, HasDerivAt (fun t ↦ B t i j) (C i j) 0)
    (n : ℕ) (hz : ∀ t, 0 < (A t ^ n).trace) (hw : ∀ t, 0 < (A t ^ (2 * n)).trace) :
    let f := fun t ↦ 2 * Real.log ((A t ^ n).trace) - Real.log ((A t ^ (2 * n)).trace)
    let T := A 0
    let J := B 0
    let z := (T ^ n).trace
    let w := (T ^ (2 * n)).trace
    DifferentiableAt ℝ f 0 ∧ HasDerivAt (deriv f)
      (2 * (n : ℝ) * (((C * T ^ (n - 1)).trace / z - (C * T ^ (2 * n - 1)).trace / w) +
        (((J * powDeriv T J (n - 1)).trace / z - (n : ℝ) * ((J * T ^ (n - 1)).trace / z) ^ 2) -
         ((J * powDeriv T J (2 * n - 1)).trace / w -
           2 * (n : ℝ) * ((J * T ^ (2 * n - 1)).trace / w) ^ 2)))) 0 := by
  have dh (t : ℝ) := hasDerivAt_defect (hA t) n (hz t).ne' (hw t).ne'
  intro f T J z w
  refine ⟨(dh 0).differentiableAt, ?_⟩
  rw [show deriv f = (fun t ↦ 2 * (n : ℝ) * ((B t * A t ^ (n - 1)).trace / (A t ^ n).trace -
    (B t * A t ^ (2 * n - 1)).trace / (A t ^ (2 * n)).trace)) from funext fun t ↦ (dh t).deriv]
  have d₁ := mean_derivative (hA 0) hB n (hz 0).ne'
  have d₂ := mean_derivative (hA 0) hB (2 * n) (hw 0).ne'
  refine ((d₁.sub d₂).const_mul (2 * (n : ℝ))).congr_deriv ?_
  dsimp only [z,w,T,J]
  push_cast
  ring

end Derivatives

section Compression

open Aperanton.WilsonContact (pairing)
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem col_pair (U C : Matrix I I ℝ) (i : I) :
    pairing (fun j ↦ U j i) C (fun j ↦ U j i) = (Uᵀ * C * U) i i := by
  simp only [pairing,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem col_degree (U : Matrix I I ℝ) (d : I → ℝ) (i : I) :
    ∑ j, d j ^ 2 * U j i ^ 2 = (Uᵀ * diagonal d ^ 2 * U) i i := by
  rw [Matrix.diagonal_pow, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal,Matrix.transpose_apply,Pi.pow_apply]
  ring

private theorem compression {U T : Matrix I I ℝ} {x : I → ℝ}
    (hT : T = U * diagonal x * Uᵀ)
    (d : I → ℝ) (i : I) :
    pairing (fun j ↦ d j * U j i) T (fun j ↦ d j * U j i) =
      ∑ j, x j * (Uᵀ * diagonal d * U) i j ^ 2 := by
  let R := Uᵀ * diagonal d * U
  have hr : Rᵀ = R := WilsonPairs.rotated_symm U _ (Matrix.diagonal_transpose d)
  have he : pairing (fun j ↦ d j * U j i) T (fun j ↦ d j * U j i) =
      ((diagonal d * U)ᵀ * T * (diagonal d * U)) i i := by
    rw [← col_pair]
    simp only [Matrix.diagonal_mul]
  rw [he,hT]
  have hm : (diagonal d * U)ᵀ * (U * diagonal x * Uᵀ) * (diagonal d * U) =
      R * diagonal x * R := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [R,Matrix.mul_assoc]
  rw [hm,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal,show R j i = R i j from congrArg (fun W : Matrix I I ℝ ↦ W i j) hr]
  change R i j * x j * R i j = x j * R i j ^ 2
  ring

private theorem contact_trace {U T C : Matrix I I ℝ} {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hU : Uᵀ * U = 1) (hV : U * Uᵀ = 1)
    (hT : T = U * diagonal x * Uᵀ) (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    {n : ℕ} (hn : 1 ≤ n) {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = (T ^ n).trace) (hW : w = (T ^ (2 * n)).trace)
    {s b : ℝ} (hb : 0 < b)
    (hm : (T ^ n * diagonal d ^ (2 * (n + 1))).trace ≤ b ^ (2 * (n + 1)) * z)
    (hl : (T ^ n * diagonal d ^ 2).trace ≤ b ^ 2 * z)
    (hC : ∀ (u : I → ℝ) (r : ℝ), (∑ j, u j ^ 2) = 1 → T *ᵥ u = r • u →
      -s ^ 2 * r + r / 2 * (∑ j, d j ^ 2 * u j ^ 2) ≤ pairing u C u ∧
        pairing u C u ≤ (2 * s ^ 2 + s) * r +
          3 / 2 * pairing (fun j ↦ d j * u j) T (fun j ↦ d j * u j) +
          r / 2 * (∑ j, d j ^ 2 * u j ^ 2)) :
    (C * T ^ (n - 1)).trace / z - (C * T ^ (2 * n - 1)).trace / w ≤
      ((z ^ 2 - w) * (3 * s ^ 2 + s + 14 * b ^ 2) +
       7 * (z ^ 2 * b ^ 2 / 2 ^ n)) / z ^ 2 := by
  let D : Matrix I I ℝ := diagonal d
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal hd
  have ht : Dᵀ = D := Matrix.diagonal_transpose _
  have hc (i : I) :
      -s ^ 2 * x i + x i / 2 * (Uᵀ * D ^ 2 * U) i i ≤ (Uᵀ * C * U) i i ∧
      (Uᵀ * C * U) i i ≤ (2 * s ^ 2 + s) * x i +
        3 / 2 * (∑ j, x j * (Uᵀ * D * U) i j ^ 2) +
          x i / 2 * (Uᵀ * D ^ 2 * U) i i := by
    have he : ∑ j, U j i ^ 2 = 1 := by
      have h := congrArg (fun Q : Matrix I I ℝ ↦ Q i i) hU
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.one_apply_eq] using h
    have heig : T *ᵥ (fun j ↦ U j i) = x i • fun j ↦ U j i := by
      have hh : T * U = U * diagonal x := by
        rw [hT, Matrix.mul_assoc _ Uᵀ U, hU, Matrix.mul_one]
      funext j
      change (T * U) j i = x i * U j i
      rw [hh, Matrix.mul_diagonal,mul_comm]
    have h := hC (fun j ↦ U j i) (x i) he heig
    rw [col_pair, compression hT d i,col_degree] at h
    exact h
  have hZ' : z = ∑ i, x i ^ n := by rw [hZ,hT,trace_conj_diag_pow U x hU hV]
  have hW' : w = ∑ i, x i ^ (2 * n) := by rw [hW,hT,trace_conj_diag_pow U x hU hV]
  have hwz : w ≤ z ^ 2 := by
    rw [hZ',hW']
    simp_rw [Nat.mul_comm 2 n,pow_mul]
    exact ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D.sum_sq_le_sq_sum _ _
      (fun i _ ↦ pow_nonneg (hx i) n)
  have hv := row_square D U ht hV
  have hlow (i : I) : -s ^ 2 * x i ≤ (Uᵀ * C * U) i i := by
    have hpos : 0 ≤ (Uᵀ * D ^ 2 * U) i i :=
      (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)).trans_eq (hv i)
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg (hx i) two_pos.le) hpos))
      (hc i).1
  have h1 := row_moment hx hU hV hT hD n 1
  simp only [pow_one,mul_one] at h1
  rw [hT,trace_mul_conj_diag_pow U C x hU hV, trace_mul_conj_diag_pow U C x hU hV]
  exact second_cost hx hn hz hw hZ' hW' hwz (fun i ↦ (Uᵀ * C * U) i i) hlow
    _ (WilsonPairs.rotated_symm U D ht) _ hv (fun i ↦ (hc i).2) hb
    ((row_moment hx hU hV hT hD n (n + 1)).trans hm) (h1.trans hl)

end Compression

private theorem assemble {n : ℕ} (hn : 1 ≤ n) {z w s t b L q r : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hwz : w ≤ z ^ 2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hb : t + 2 ≤ b) (hsL : s ≤ L) (hbL : b ≤ L)
    (hq : q ≤ ((z ^ 2 - w) * (3 * s ^ 2 + s + 14 * b ^ 2) +
       7 * (z ^ 2 * b ^ 2 / 2 ^ n)) / z ^ 2)
    (hr : r ≤ 2 * ((n : ℝ) - 1) *
        (2 * ((z ^ 2 - w) * (s ^ 2 + 4 * b ^ 2) + z ^ 2 * b ^ 2 / 4 ^ n)) / z ^ 2 +
        (1 - w / z ^ 2) * (2 * (s ^ 2 + (t + 2) ^ 2))) :
    2 * (n : ℝ) * (q + r) ≤
      (10 * (n : ℝ) * L) ^ 2 * (2 * Real.log z - Real.log w + 1 / 2 ^ n) := by
  let a := 1 - w / z ^ 2
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hwz)
  have he : a ≤ 2 * Real.log z - Real.log w := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < w / z ^ 2)
    rw [Real.log_div hw.ne' (by positivity),Real.log_pow,Nat.cast_ofNat] at h
    unfold a
    linarith
  let u := 1 / (2:ℝ)^n
  have hu : 0 ≤ u := by unfold u; positivity
  have hk : 1 / (4 : ℝ)^n ≤ u :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hb' : 0 ≤ b := by linarith
  have hs2 := pow_le_pow_left₀ hs hsL 2
  have hb2 := pow_le_pow_left₀ hb' hbL 2
  have ht2 := pow_le_pow_left₀ (by positivity) (hb.trans hbL) 2
  have hL : L ≤ L ^ 2 := by nlinarith
  have hq' : q ≤ a * (3 * s ^ 2 + s + 14 * b ^ 2) + 7 * u * b ^ 2 := by
    refine hq.trans_eq ?_
    unfold a u
    field_simp
  have hr' : r ≤ 4 * ((n : ℝ) - 1) * (a * (s ^ 2 + 4 * b ^ 2) + (1 / 4 ^ n) * b ^ 2) +
      a * (2 * (s ^ 2 + (t + 2) ^ 2)) := by
    refine hr.trans_eq ?_
    unfold a
    field_simp
    ring
  have hq1 : q ≤ 18 * (a + u) * L ^ 2 := by
    linarith only [hq',mul_le_mul_of_nonneg_left hs2 ha,mul_le_mul_of_nonneg_left hb2 ha,
      mul_le_mul_of_nonneg_left (hsL.trans hL) ha,mul_le_mul_of_nonneg_left hb2 hu,
      mul_nonneg hu (sq_nonneg L)]
  have hpiece : a * (s ^ 2 + 4 * b ^ 2) + 1 / 4 ^ n * b ^ 2 ≤ 5 * (a + u) * L ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hs2 ha,mul_le_mul_of_nonneg_left hb2 ha,
      mul_le_mul_of_nonneg_left hb2 hu,mul_le_mul_of_nonneg_right hk (sq_nonneg b),
      mul_nonneg hu (sq_nonneg L)]
  have ha' := mul_nonneg (add_nonneg ha hu) (sq_nonneg L)
  have har : q + r ≤ 50 * (n : ℝ) * (a + u) * L ^ 2 := by
    linarith only [hq1, hr', mul_le_mul_of_nonneg_left hpiece (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left ht2 ha,mul_le_mul_of_nonneg_left hs2 ha,
      mul_nonneg hu (sq_nonneg L), ha', mul_le_mul_of_nonneg_right h1 ha']
  apply (mul_le_mul_of_nonneg_left har (by positivity : 0 ≤ 2 * (n : ℝ))).trans
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (add_le_add he (le_refl u)) (sq_nonneg _))
  ring

section Wilson

open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
  (trace_gramSlice_pow_pos sum_sq_le_sq_sum)
open Aperanton.CentreFluxSectorTrace4D (gramSlice_posSemidef)
open Aperanton.WilsonSlabCluster4D (polyPartition4D_eq_trace_pow')

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
  (K : ℕ) {β : ℝ}

/-- Signed curvature at every polynomial cutoff. The two layer sizes are
counted once each. The residual term decays geometrically in the time length. -/
theorem polynomial (hβ : 0 < β) {n : ℕ} [NeZero n] (hn : 2 ≤ n) {L : ℝ}
    (hs : β * (2 * (d : ℝ) + 1) * Fintype.card (Plaquette3D M) ≤ L)
    (ht : β * (2 * (d : ℝ) + 1) * Fintype.card (Link3D M) + ((2 * (n + 1) : ℕ) : ℝ) ≤ L) :
    let f := fun t ↦ polyAxis0Defect G R (β * Real.exp t) K n M
    ∃ v q : ℝ, HasDerivAt f v 0 ∧ HasDerivAt (deriv f) q 0 ∧
      q ≤ (10 * (n : ℝ) * L) ^ 2 * (f 0 + 1 / 2 ^ n) := by
  classical
  let A := fun t : ℝ ↦ gramSlice G M R (β * Real.exp t) (K := K)
  let B := fun t : ℝ ↦ insertion G M R (β * Real.exp t) K
  let T := gramSlice G M R β (K := K)
  let J := insertion G M R β K
  let z := (T ^ n).trace
  let w := (T ^ (2 * n)).trace
  let s := β * (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ)
  let l := β * (2 * (d : ℝ) + 1) * (Fintype.card (Link3D M) : ℝ)
  let b := l + ((2 * (n + 1) : ℕ) : ℝ)
  have h0 (t : ℝ) : 0 < β * Real.exp t := mul_pos hβ (Real.exp_pos _)
  have hA (t : ℝ) (i j : SliceMode M d K) :
      HasDerivAt (fun r ↦ A r i j) (B t i j) t := by
    have h := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M R
      (K := K) (h0 t)).2.2.2 i j
    refine (h.comp t ((Real.hasDerivAt_exp t).const_mul β)).congr_deriv ?_
    exact mul_comm _ _
  obtain ⟨C,_,hc,hdiag⟩ := WilsonContact.exists_contact G M R K hβ
  have hB (i j : SliceMode M d K) : HasDerivAt (fun t ↦ B t i j) (C i j) 0 := hc i j
  have hz (t : ℝ) : 0 < (A t ^ n).trace :=
    trace_gramSlice_pow_pos G R (h0 t).le M (NeZero.pos n)
  have hw (t : ℝ) : 0 < (A t ^ (2 * n)).trace :=
    trace_gramSlice_pow_pos G R (h0 t).le M (by omega)
  have hf : (fun t ↦ polyAxis0Defect G R (β * Real.exp t) K n M) =
      fun t ↦ 2 * Real.log (A t ^ n).trace - Real.log (A t ^ (2 * n)).trace := by
    funext t
    unfold polyAxis0Defect
    rw [polyPartition4D_eq_trace_pow' G R (h0 t).le,polyPartition4D_eq_trace_pow' G R (h0 t).le]
  have hi := second_trace (A := A) (B := B) (C := C) hA hB n hz hw
  have hA0 : A 0 = T := by simp [A,T]
  have hB0 : B 0 = J := by simp [B,J]
  intro f
  unfold f
  dsimp only at hi
  rw [hA0, hB0] at hi
  rw [hf]
  refine ⟨_,_,hi.1.hasDerivAt,hi.2,?_⟩
  have hh0 : polyAxis0Defect G R (β * Real.exp 0) K n M =
      2 * Real.log z - Real.log w := by
    have e := congrFun hf 0
    change polyAxis0Defect G R (β * Real.exp 0) K n M =
      2 * Real.log (A 0 ^ n).trace - Real.log (A 0 ^ (2 * n)).trace at e
    rw [hA0] at e
    exact e
  rw [hh0]
  have hT := gramSlice_posSemidef G (Ms := M) R β (K := K)
  obtain ⟨U,hU,hV,hspec⟩ := exists_frame T hT.1
  let x := hT.1.eigenvalues
  have hx : ∀ i, 0 ≤ x i := hT.eigenvalues_nonneg
  have hz0 : 0 < z := trace_gramSlice_pow_pos G R hβ.le M (NeZero.pos n)
  have hw0 : 0 < w := trace_gramSlice_pow_pos G R hβ.le M (by omega)
  have hwz : w ≤ z ^ 2 := by
    unfold w z
    rw [hspec,trace_conj_diag_pow U x hU hV,trace_conj_diag_pow U x hU hV]
    simp_rw [Nat.mul_comm 2 n,pow_mul]
    exact sum_sq_le_sq_sum _ _ (fun i _ ↦ pow_nonneg (hx i) n)
  have hl : 0 ≤ l := by unfold l; positivity
  have hb : l + 2 ≤ b := by unfold b; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hm := trace_temporalEnergy_pow_le G R hβ.le M (K := K) n (2 * (n + 1))
  have hd := trace_temporalEnergy_pow_le G R hβ.le M (K := K) n 2
  rw [Nat.cast_ofNat] at hd
  have hd' := hd.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hb 2) hz0.le)
  have hct := contact_trace (C := C) hx hU hV hspec totalDegree totalDegree_nonneg
    (show 1 ≤ n by omega) hz0 hw0 rfl rfl (s := s) (b := b) (by linarith only [hb,hl]) hm hd'
  have hh := connected_wilson G M R (K := K) hβ hn n
  refine assemble (show 1 ≤ n by omega) hz0 hw0 hwz (by unfold s; positivity : 0 ≤ s)
    hl hb hs ht (hct ?_) hh
  intro u r hu he
  have hc' := hdiag u r hu he
  have heq : (fun i : SliceMode M d K ↦ (sliceModeDeg i : ℝ)) = totalDegree := by
    funext i
    rw [sliceModeDeg,totalDegree,Nat.cast_sum]
  dsimp only at hc'
  have ee : ∀ i : SliceMode M d K, (sliceModeDeg i : ℝ) = totalDegree i := congrFun heq
  simp only [ee] at hc'
  exact hc'

end Wilson

end
end Aperanton.WilsonHessian
