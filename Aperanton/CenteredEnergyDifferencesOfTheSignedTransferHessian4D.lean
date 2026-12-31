/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedSecondContactAndTheWilsonCovarianceAtAllCutoffs4D

/-!
# Centered energy differences in the signed transfer Hessian

Combine the second contact and both squared means before estimating the
signed covariance. A common energy shift drops out of every term. The
positive variance uses only energy differences. A pair with a principal
endpoint contributes nonpositively off the diagonal.

For the interacting Wilson transfer the diagonal derivative vanishes on
the null space. This permits the expectation formula even at length two.
The identities retain the sizes of the contrasts as quantities to estimate.
-/

namespace Aperanton.WilsonContrast

set_option autoImplicit false
noncomputable section
open Finset Matrix
open Aperanton.WilsonPairs Aperanton.WilsonConnected Aperanton.SliceTransferDeriv4D
open private off split_pair from Aperanton.ConnectedSignedPairEstimateInTheWilsonHessian4D

section Spectrum
variable {I : Type*} [Fintype I]

/-- Connected signed difference in a fixed orthogonal eigenbasis, per step. -/
def hessian (x : I → ℝ) (B C : Matrix I I ℝ) (n : ℕ) (z w : ℝ) : ℝ :=
  (m x C n z - m x C (2 * n) w) +
    ((pairMean x B n z - (n : ℝ) * m x B n z ^ 2) -
      (pairMean x B (2 * n) w - 2 * (n : ℝ) * m x B (2 * n) w ^ 2))

/-- Variance of the diagonal energies, without inverse eigenvalues. -/
def spread (x : I → ℝ) (B : Matrix I I ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (∑ i, ∑ j, (x i * x j) ^ (n - 2) * (x j * B i i - x i * B j j) ^ 2) / (2 * z ^ 2)

/-- Mean contact with the diagonal energy square removed. -/
def contact (x : I → ℝ) (B C : Matrix I I ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (∑ i, x i ^ (n - 2) * (x i * C i i - B i i ^ 2)) / z

theorem spread_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (B : Matrix I I ℝ)
    (n : ℕ) (z : ℝ) : 0 ≤ spread x B n z :=
  div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
    mul_nonneg (pow_nonneg (mul_nonneg (hx i) (hx j)) _) (sq_nonneg _)) (by positivity)

/-- Zero modes require a check at length two, since the factor x^(n-2)
in the polynomial formula may equal one. -/
theorem contact_eq {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} {B : Matrix I I ℝ}
    (h0 : ∀ i, x i = 0 → B i i = 0) (C : Matrix I I ℝ) (z : ℝ) :
    contact x B C n z =
      (∑ i, x i ^ n * (C i i / x i - (B i i / x i) ^ 2)) / z := by
  unfold contact
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = 0
  · simp [h0 i h, h]
  rw [show x i ^ n = x i ^ (n - 2) * x i ^ 2 by rw [← pow_add, Nat.sub_add_cancel hn]]
  field_simp

private theorem spread_eq {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (B : Matrix I I ℝ)
    {z : ℝ} (hz : 0 < z) (hZ : z = ∑ i, x i ^ n) :
    spread x B n z = (∑ i, x i ^ (n - 2) * B i i ^ 2) / z - m x B n z ^ 2 := by
  unfold spread m
  rw [div_mul_eq_div_div, ← diagonal_variance hn x (fun i ↦ B i i), ← hZ]
  field_simp

private theorem contact_sub {n : ℕ} (hn : 2 ≤ n) (x : I → ℝ)
    (B C : Matrix I I ℝ) (z : ℝ) :
    contact x B C n z = m x C n z - (∑ i, x i ^ (n - 2) * B i i ^ 2) / z := by
  unfold contact m
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sub, ← mul_assoc, ← pow_succ, show n - 2 + 1 = n - 1 by omega]

variable [DecidableEq I]

/-- The off-diagonal entries with their signed geometric coefficients. -/
def cross (x : I → ℝ) (B : Matrix I I ℝ) (n : ℕ) (z w : ℝ) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else
    (w * pair n (x i) (x j) - z * pair (2 * n) (x i) (x j)) * B i j ^ 2) / (z * w)

/-- Restrict the off-diagonal comparison to pairs strictly below the trace
ratio at both endpoints. The retained coefficients keep their signs. -/
def excited (x : I → ℝ) (B : Matrix I I ℝ) (n : ℕ) (z w : ℝ) : ℝ :=
  (∑ i, ∑ j, if i ≠ j ∧ z * x i ^ n < w ∧ z * x j ^ n < w then
    (w * pair n (x i) (x j) - z * pair (2 * n) (x i) (x j)) * B i j ^ 2 else 0) / (z * w)

private theorem cross_eq (x : I → ℝ) (B : Matrix I I ℝ) (n : ℕ)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    cross x B n z w = pairMean x (off B) n z - pairMean x (off B) (2 * n) w := by
  rw [pairMean, pairMean, div_sub_div _ _ hz.ne' hw.ne', cross, sum_mul, mul_sum,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j
  · simp [h, off]
  · simp only [off, of_apply, ite_eq_right h]
    ring

/-- Both means and the second derivative enter the same identity. -/
theorem hessian_eq {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} {z w : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    (B C : Matrix I I ℝ) :
    hessian x B C n z w = (contact x B C n z - contact x B C (2 * n) w) +
      (n : ℝ) * spread x B n z - 2 * (n : ℝ) * spread x B (2 * n) w + cross x B n z w := by
  have hn' : 2 ≤ 2 * n := by omega
  have hh (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
      pairMean x B k t = pairMean x (off B) k t +
        ((k : ℝ) - 1) * ((∑ i, x i ^ (k - 2) * B i i ^ 2) / t) :=
    split_pair hk x B t
  rw [hessian, contact_sub hn, contact_sub hn', spread_eq hn B hz hZ,
    spread_eq hn' B hw hW, cross_eq x B n hz hw, hh n hn, hh (2 * n) hn']
  push_cast
  ring

theorem cross_le_excited {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (B : Matrix I I ℝ) :
    cross x B n z w ≤ excited x B n z w := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_)
    (mul_pos hz hw).le
  by_cases e : i = j
  · simp [e]
  rw [ite_eq_right e]
  split
  · exact le_rfl
  · rename_i h
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    by_cases hi : z * x i ^ n < w
    · rw [WilsonPairs.pair_comm n, WilsonPairs.pair_comm (2 * n)]
      exact signed_pair_nonpos hn (hx j) (hx i) hz.le
        (le_of_not_gt fun hj ↦ h ⟨e,hi,hj⟩)
    · exact signed_pair_nonpos hn (hx i) (hx j) hz.le (le_of_not_gt hi)

/-- The full-circle diagonal variance has a nonpositive coefficient. No sign
assumption on the derivative diagonal is needed. -/
theorem hessian_le {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n)) (B C : Matrix I I ℝ) :
    hessian x B C n z w ≤ (contact x B C n z - contact x B C (2 * n) w) +
      (n : ℝ) * spread x B n z + excited x B n z w := by
  rw [hessian_eq hn hz hw hZ hW]
  exact add_le_add (sub_le_self _ (mul_nonneg (by positivity) (spread_nonneg hx B _ _)))
    (cross_le_excited hn hx hz hw B)

/-- A scalar exponential tilt of the transfer changes neither energy
differences nor the centered contact, even on the kernel. -/
theorem hessian_shift {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} {z w : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    (B C : Matrix I I ℝ) (a : ℝ) :
    hessian x (B + a • diagonal x) (C + (2 * a) • B + a ^ 2 • diagonal x) n z w =
      hessian x B C n z w := by
  have hc (p : ℕ) (t : ℝ) :
      contact x (B + a • diagonal x) (C + (2 * a) • B + a ^ 2 • diagonal x) p t =
      contact x B C p t := by
    unfold contact
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq]
    ring
  have hs (p : ℕ) (t : ℝ) : spread x (B + a • diagonal x) p t = spread x B p t := by
    unfold spread
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq]
    ring
  rw [hessian_eq hn hz hw hZ hW, hessian_eq hn hz hw hZ hW B C, hc, hc, hs, hs]
  congr 1
  unfold cross
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j <;> simp [h]

omit [DecidableEq I] in
/-- The difference of contact means is exactly a sum weighted by missing
trace mass, recentered at the full-circle contact. -/
theorem contact_difference {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} {z w : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    {B : Matrix I I ℝ} (h0 : ∀ i, x i = 0 → B i i = 0) (C : Matrix I I ℝ) :
    contact x B C n z - contact x B C (2 * n) w =
      (∑ i, (z - x i ^ n) * x i ^ n *
        (C i i / x i - (B i i / x i) ^ 2 - contact x B C (2 * n) w)) / z ^ 2 := by
  let k := fun i ↦ C i i / x i - (B i i / x i) ^ 2
  have he (i : I) : (z - x i ^ n) * x i ^ n * k i =
      z * (x i ^ n * k i) - x i ^ (2 * n) * k i := by
    rw [two_mul, pow_add]
    ring
  have hm : (∑ i, (z - x i ^ n) * x i ^ n) = z ^ 2 - w := by
    simp only [sub_mul, ← pow_add, ← two_mul, sum_sub_distrib, ← mul_sum, ← hZ, ← hW, sq]
  rw [contact_eq hn h0, contact_eq (show 2 ≤ 2 * n by omega) h0]
  change (∑ i, x i ^ n * k i) / z - (∑ i, x i ^ (2 * n) * k i) / w =
    (∑ i, (z - x i ^ n) * x i ^ n * (k i - (∑ j, x j ^ (2 * n) * k j) / w)) / z ^ 2
  simp only [mul_sub, he, sum_sub_distrib, ← sum_mul, hm, ← mul_sum]
  field_simp
  ring

/-- Only a one-sided oscillation of the centered contact above its full
mean is needed, with coefficient exactly the missing trace mass. -/
theorem hessian_le_oscillation {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    {B : Matrix I I ℝ} (h0 : ∀ i, x i = 0 → B i i = 0) (C : Matrix I I ℝ) {d : ℝ}
    (hd : ∀ i, 0 < x i →
      C i i / x i - (B i i / x i) ^ 2 - contact x B C (2 * n) w ≤ d) :
    hessian x B C n z w ≤ (1 - w / z ^ 2) * d +
      (n : ℝ) * spread x B n z + excited x B n z w := by
  refine (hessian_le hn hx hz hw hZ hW B C).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [contact_difference hn hz hw hZ hW h0 C]
  have hm : (∑ i, (z - x i ^ n) * x i ^ n) = z ^ 2 - w := by
    simp only [sub_mul, ← pow_add, ← two_mul, sum_sub_distrib, ← mul_sum, ← hZ, ← hW, sq]
  calc
    _ ≤ (∑ i, (z - x i ^ n) * x i ^ n * d) / z ^ 2 := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun i hi ↦ ?_) (sq_nonneg z)
      rcases (hx i).eq_or_lt with e|h
      · simp [← e, zero_pow (show n ≠ 0 by omega)]
      have hle : x i ^ n ≤ z :=
        (single_le_sum (fun j _ ↦ pow_nonneg (hx j) n) hi).trans_eq hZ.symm
      exact mul_le_mul_of_nonneg_left (hd i h) (mul_nonneg (sub_nonneg.mpr hle) (pow_nonneg h.le _))
    _ = _ := by rw [← sum_mul, hm]; field_simp


omit [DecidableEq I] in
private theorem hessian_sub (x : I → ℝ) (B C : Matrix I I ℝ) (n : ℕ) (z w c : ℝ) :
    hessian x B (C - c • B) n z w =
      hessian x B C n z w - c * (m x B n z - m x B (2 * n) w) := by
  have hh (k : ℕ) (t : ℝ) : m x (C - c • B) k t = m x C k t - c * m x B k t := by
    unfold m
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, mul_left_comm _ c,
      sum_sub_distrib, ← mul_sum]
    ring
  rw [hessian, hessian, hh, hh]
  ring

/-- Tangency to the positive cone forces the diagonal insertion on the
kernel to vanish, without a rank assumption on the transfer. -/
theorem diagonal_null {A : ℝ → Matrix I I ℝ} {B : Matrix I I ℝ}
    (hA : ∀ t, (A t).PosSemidef)
    (hd : ∀ i j, HasDerivAt (fun t ↦ A t i j) (B i j) 0)
    {x : I → ℝ} {U : Matrix I I ℝ} (hU : Uᵀ * U = 1) (hT : A 0 = U * diagonal x * Uᵀ)
    (i : I) (hi : x i = 0) : (Uᵀ * B * U) i i = 0 := by
  have he : Uᵀ * A 0 * U = diagonal x := by
    rw [hT]
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  have hm : IsLocalMin (fun t ↦ (Uᵀ * A t * U) i i) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change (Uᵀ * A 0 * U) i i ≤ (Uᵀ * A t * U) i i
    rw [he, diagonal_apply_eq, hi]
    have hp := (hA t).conjTranspose_mul_mul_same U
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hp
    exact hp.diag_nonneg
  have hc (V : Matrix I I ℝ) (j k : I) :
      HasDerivAt (fun _ : ℝ ↦ V j k) ((0 : Matrix I I ℝ) j k) 0 :=
    hasDerivAt_const _ _
  have h₁ := hasDerivAt_mul_entry (A := fun _ ↦ Uᵀ) (A' := 0) (B := A) (hc Uᵀ) hd
  have h₂ := hasDerivAt_mul_entry (A := fun t ↦ Uᵀ * A t) (B := fun _ ↦ U) (B' := 0)
    h₁ (hc U) i i
  simpa only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]
    using hm.hasDerivAt_eq_zero h₂

/-- The ordinary derivative corresponds to c = 1 and the logarithmic one to
c = 0. The same eigenbasis works for every c. -/
theorem trace_identity {A B : ℝ → Matrix I I ℝ} {C : Matrix I I ℝ}
    (hA : ∀ t i j, HasDerivAt (fun r ↦ A r i j) (B t i j) t)
    (hB : ∀ i j, HasDerivAt (fun t ↦ B t i j) (C i j) 0)
    (hS : (B 0)ᵀ = B 0)
    {x : I → ℝ} {U : Matrix I I ℝ} (hU : Uᵀ * U = 1) (hV : U * Uᵀ = 1)
    (hT : A 0 = U * diagonal x * Uᵀ)
    (n : ℕ) (hz : ∀ t, 0 < (A t ^ n).trace) (hw : ∀ t, 0 < (A t ^ (2 * n)).trace) :
    let f := fun t ↦ 2 * Real.log ((A t ^ n).trace) - Real.log ((A t ^ (2 * n)).trace)
    let z := (A 0 ^ n).trace
    let w := (A 0 ^ (2 * n)).trace
    let J := Uᵀ * B 0 * U
    ∃ v q : ℝ, HasDerivAt f v 0 ∧ HasDerivAt (deriv f) q 0 ∧
      v = 2 * (n : ℝ) * (m x J n z - m x J (2 * n) w) ∧
      ∀ c : ℝ, q - c * v = 2 * (n : ℝ) * hessian x J (Uᵀ * C * U - c • J) n z w := by
  intro f z w J
  have hv := hasDerivAt_defect (hA 0) n (hz 0).ne' (hw 0).ne'
  have hq := (WilsonHessian.second_trace hA hB n hz hw).2
  refine ⟨_, _, hv, hq, ?_, ?_⟩
  · unfold m J z w
    rw [hT, trace_mul_conj_diag_pow U _ x hU hV, trace_mul_conj_diag_pow U _ x hU hV]
  · intro c
    rw [hessian_sub]
    unfold hessian m pairMean J z w
    simp only [hT, trace_mul_conj_diag_pow U _ x hU hV, trace_powDeriv_pairs U _ x hU hV hS]
    ring


/-- The triangular charge of the signed off-diagonal term sees neither
the diagonal energy nor any entry in a principal row or column. -/
theorem excited_le {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    (B : Matrix I I ℝ) (hB : Bᵀ = B) :
    excited x B n z w ≤ 2 * ((n : ℝ) - 1) *
      (∑ i, (z - x i ^ n) * x i ^ (n - 2) *
        (∑ j, if i ≠ j ∧ z * x i ^ n < w ∧ x j ≤ x i then B i j ^ 2 else 0)) / z ^ 2 := by
  let P : Matrix I I ℝ := Matrix.of fun i j ↦
    if i ≠ j ∧ z * x i ^ n < w ∧ z * x j ^ n < w then B i j else 0
  have hP : Pᵀ = P := by
    ext i j
    have e : B j i = B i j := congrArg (fun V : Matrix I I ℝ ↦ V i j) hB
    simp only [Matrix.transpose_apply, P, of_apply, e, ne_comm (a := j) (b := i),
      and_comm (a := z * x j ^ n < w) (b := z * x i ^ n < w)]
  have hxz (i : I) : x i ^ n ≤ z :=
    (single_le_sum (fun j _ ↦ pow_nonneg (hx j) n) (mem_univ i)).trans_eq hZ.symm
  have hwz : w ≤ z ^ 2 := by
    rw [hZ,hW]
    simp_rw [Nat.mul_comm 2 n, pow_mul]
    exact ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D.sum_sq_le_sq_sum _ _
      (fun i _ ↦ pow_nonneg (hx i) n)
  have he (i j : I) : (if x j ≤ x i then P i j ^ 2 else 0) =
      (if i ≠ j ∧ z * x i ^ n < w ∧ x j ≤ x i then B i j ^ 2 else 0) := by
    by_cases hji : x j ≤ x i
    · by_cases h : z * x i ^ n < w
      · have h' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hx j) hji n) hz.le) h
        simp [hji, P, h, h', ite_pow]
      · simp [hji, P, h]
    · simp [hji]
  have hb := signed_sum_relative_tri hn hx hz hw.le hxz hwz P hP
  simp only [he] at hb
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hb (mul_pos hz hw).le).trans_eq ?_)
  · unfold excited
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [P, of_apply]
    split <;> simp
  · field_simp


end Spectrum

section Wilson
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonRows
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
  (trace_gramSlice_pow_pos)
open Aperanton.CentreFluxSectorTrace4D (gramSlice_posSemidef)
open Aperanton.WilsonSlabCluster4D (polyPartition4D_eq_trace_pow')

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
  (K : ℕ) [DecidableEq (SliceMode M d K)] {β : ℝ}

/-- Exact first and signed second derivatives of the interacting Wilson
comparison at every cutoff. The spectral frame is chosen only at t = 0. -/
theorem polynomial (hβ : 0 < β) {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    let f := fun t ↦ polyAxis0Defect G R (β * Real.exp t) K n M
    let T := gramSlice G M R β (K := K)
    let J := insertion G M R β K
    let z := (T ^ n).trace
    let w := (T ^ (2 * n)).trace
    ∃ v q : ℝ, ∃ U C : Matrix (SliceMode M d K) (SliceMode M d K) ℝ,
    ∃ x : SliceMode M d K → ℝ, HasDerivAt f v 0 ∧ HasDerivAt (deriv f) q 0 ∧
      (∀ i j, HasDerivAt (fun t ↦ insertion G M R (β * Real.exp t) K i j) (C i j) 0) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ T = U * diagonal x * Uᵀ ∧
      (∀ i, 0 ≤ x i) ∧ 0 < z ∧ 0 < w ∧ z = (∑ i, x i ^ n) ∧ w = (∑ i, x i ^ (2 * n)) ∧
      (∀ i, x i = 0 → (Uᵀ * J * U) i i = 0) ∧
      v = 2 * (n : ℝ) * (m x (Uᵀ * J * U) n z - m x (Uᵀ * J * U) (2 * n) w) ∧
      ∀ c : ℝ, q - c * v = 2 * (n : ℝ) *
        hessian x (Uᵀ * J * U) (Uᵀ * C * U - c • (Uᵀ * J * U)) n z w := by
  intro f T J z w
  let A := fun t : ℝ ↦ gramSlice G M R (β * Real.exp t) (K := K)
  let B := fun t : ℝ ↦ insertion G M R (β * Real.exp t) K
  have h0 (t : ℝ) : 0 < β * Real.exp t := mul_pos hβ (Real.exp_pos _)
  have hA (t : ℝ) (i j : SliceMode M d K) :
      HasDerivAt (fun r ↦ A r i j) (B t i j) t := by
    have h := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M R
      (K := K) (h0 t)).2.2.2 i j
    refine (h.comp t ((Real.hasDerivAt_exp t).const_mul β)).congr_deriv ?_
    exact mul_comm _ _
  obtain ⟨C,_,hc,_⟩ := WilsonContact.exists_contact G M R K hβ
  have hB (i j : SliceMode M d K) : HasDerivAt (fun t ↦ B t i j) (C i j) 0 := hc i j
  have hz (t : ℝ) : 0 < (A t ^ n).trace :=
    trace_gramSlice_pow_pos G R (h0 t).le M (NeZero.pos n)
  have hw (t : ℝ) : 0 < (A t ^ (2 * n)).trace :=
    trace_gramSlice_pow_pos G R (h0 t).le M (by omega)
  have hf : f = fun t ↦ 2 * Real.log (A t ^ n).trace - Real.log (A t ^ (2 * n)).trace := by
    funext t
    unfold f polyAxis0Defect
    rw [polyPartition4D_eq_trace_pow' G R (h0 t).le, polyPartition4D_eq_trace_pow' G R (h0 t).le]
  have hA0 : A 0 = T := by simp [A,T]
  have hB0 : B 0 = J := by simp [B,J]
  have hS : (B 0)ᵀ = B 0 := by
    have h := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M R
      (K := K) hβ).2.2.1
    rw [hB0]
    unfold J insertion
    rw [Matrix.transpose_smul, ← Matrix.conjTranspose_eq_transpose_of_trivial, h.eq]
  have hp (t : ℝ) : (A t).PosSemidef :=
    gramSlice_posSemidef G (Ms := M) R (β * Real.exp t) (K := K)
  obtain ⟨U,hU,hV,hT⟩ := exists_frame (A 0) (hp 0).1
  let x := (hp 0).1.eigenvalues
  change A 0 = U * diagonal x * Uᵀ at hT
  have hx : ∀ i, 0 ≤ x i := (hp 0).eigenvalues_nonneg
  have hd := diagonal_null hp (hA 0) hU hT
  obtain ⟨v,q,hv,hq,hv',hq'⟩ := trace_identity hA hB hS hU hV hT n hz hw
  have hz' := hz 0
  have hw' := hw 0
  rw [hB0] at hd
  rw [hA0] at hz' hw' hT
  rw [hB0, hA0] at hv' hq'
  rw [hf]
  refine ⟨v,q,U,C,x,hv,hq,hB,hU,hV,hT,hx,hz',hw',?_,?_,hd,hv',hq'⟩
  · unfold z
    rw [hT, trace_conj_diag_pow U x hU hV]
  · unfold w
    rw [hT, trace_conj_diag_pow U x hU hV]

end Wilson
end
end Aperanton.WilsonContrast
