/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConnectedSignedPairEstimateInTheWilsonHessian4D
import Aperanton.TemporalEnergyMomentsOfTheWilsonTransferTrace4D
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

/-!
# Triangular rows of the coupling derivative of the Wilson transfer matrix

Order each pair by the larger transfer eigenvalue. On the part of row i with
x j ≤ x i, the spatial score costs at most the square of its bound times
x i squared, independent of the dimension. The temporal anticommutator on
the same part of the row costs the second moment of the total degree in
state i. Sum these costs with the two distinct eigenvalue weights.
-/

namespace Aperanton.WilsonRows

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.SliceTransferDeriv4D
open Aperanton.SliceInsertionTrace4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D (insGram_posSemidef)
open Aperanton.LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D
  (insGram_const_sub)
open private continuous_spatSliceScore from
  Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

section Rows
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem row_quad {a r b q : ℝ} (ha : 0 ≤ a) (hb : b ≤ a) (hq : q ≤ a * r)
    (ht : ∀ t : ℝ, 0 ≤ t ^ 2 * b - 2 * t * r + q) : r ≤ a ^ 2 := by
  rcases ha.eq_or_lt with ha|ha
  · subst a
    linarith [ht 1]
  · apply le_of_mul_le_mul_left _ ha
    linarith [ht a, mul_le_mul_of_nonneg_left hb (sq_nonneg a)]

/-- The compressed row estimate includes all eigenvalues tied with x i. -/
theorem spatial_row {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 ≤ s)
    {P : Matrix I I ℝ} (hP : P.PosSemidef) (hB : (s • diagonal x - P).PosSemidef)
    (i : I) :
    (∑ j, if x j ≤ x i then P i j ^ 2 else 0) ≤ (s * x i) ^ 2 := by
  let v : I → ℝ := fun j ↦ if x j ≤ x i then P i j else 0
  let e : I → ℝ := Pi.single i 1
  let r := ∑ j, if x j ≤ x i then P i j ^ 2 else 0
  have hdiag : P i i ≤ s * x i := by
    have hh : 0 ≤ (s • diagonal x - P) i i := hB.diag_nonneg
    simpa [sub_nonneg] using hh
  have hsym : P.IsSymm := by
    have h := hP.1.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hcross : e ⬝ᵥ P *ᵥ v = r := by
    rw [show e = Pi.single i (1 : ℝ) from rfl, single_dotProduct, one_mul]
    change (∑ j, P i j * v j) = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold v
    split <;> ring
  have hcross' : v ⬝ᵥ P *ᵥ e = r := hsym.dotProduct_mulVec_comm.trans hcross
  have he : e ⬝ᵥ P *ᵥ e = P i i := by
    simp [e, single_dotProduct]
  have hvs : v ⬝ᵥ (s • diagonal x) *ᵥ v ≤ s * x i * r := by
    unfold r
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
    unfold v
    split
    · rename_i hji
      linarith only [mul_le_mul_of_nonneg_left hji (mul_nonneg hs (sq_nonneg (P i j)))]
    · simp
  have hq := hB.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hq
  refine row_quad (mul_nonneg hs (hx i)) hdiag (hq.trans hvs) ?_
  intro t
  have h := hP.dotProduct_mulVec_nonneg (t • e - v)
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, he, hcross, hcross'] at h
  linarith

private theorem rotate {T U : Matrix I I ℝ} {x : I → ℝ}
    (hU : Uᵀ * U = 1) (hT : T = U * diagonal x * Uᵀ) :
    Uᵀ * T * U = diagonal x := by
  rw [hT]
  simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [Matrix.mul_assoc, hU, Matrix.mul_one]

private theorem anti_entry {T U : Matrix I I ℝ} {x : I → ℝ}
    (hU : Uᵀ * U = 1) (hV : U * Uᵀ = 1) (hT : T = U * diagonal x * Uᵀ)
    (P D : Matrix I I ℝ) (i j : I) :
    (Uᵀ * (P + (1 / 2 : ℝ) • (D * T + T * D)) * U) i j =
      (Uᵀ * P * U) i j + ((x i + x j) / 2) * (Uᵀ * D * U) i j := by
  have hmul (A B : Matrix I I ℝ) :
      Uᵀ * (A * B) * U = (Uᵀ * A * U) * (Uᵀ * B * U) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hV, Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, hmul D T, hmul T D, rotate hU hT,
    Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

private theorem row_square (D U : Matrix I I ℝ) (hD : Dᵀ = D) (hV : U * Uᵀ = 1) (i : I) :
    (∑ j, (Uᵀ * D * U) i j ^ 2) = (Uᵀ * D ^ 2 * U) i i := by
  have h : (Uᵀ * D * U) * (Uᵀ * D * U)ᵀ = Uᵀ * D ^ 2 * U := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD, sq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hV, Matrix.one_mul]
  rw [← h, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, sq]

private theorem row_charge {T U P D : Matrix I I ℝ} {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hU : Uᵀ * U = 1) (hV : U * Uᵀ = 1)
    (hT : T = U * diagonal x * Uᵀ) (hD : Dᵀ = D)
    {s : ℝ} (hs : 0 ≤ s) (hP : P.PosSemidef) (hB : (s • T - P).PosSemidef) (i : I) :
    (∑ j, if x j ≤ x i then
      (Uᵀ * (P + (1 / 2 : ℝ) • (D * T + T * D)) * U) i j ^ 2 else 0) ≤
      2 * x i ^ 2 * (s ^ 2 + (Uᵀ * D ^ 2 * U) i i) := by
  have hP' := hP.conjTranspose_mul_mul_same U
  have hB' := hB.conjTranspose_mul_mul_same U
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hP' hB'
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    rotate hU hT] at hB'
  have h := spatial_row hx hs hP' hB' i
  calc
    _ ≤ ∑ j, (2 * (if x j ≤ x i then (Uᵀ * P * U) i j ^ 2 else 0) +
        2 * x i ^ 2 * (Uᵀ * D * U) i j ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split
      · rename_i hj
        rw [anti_entry hU hV hT]
        have he := pow_le_pow_left₀ (by linarith [hx i,hx j] : 0 ≤ (x i + x j)/2)
          (by linarith : (x i + x j) / 2 ≤ x i) 2
        linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ((Uᵀ * D * U) i j)),
          sq_nonneg ((Uᵀ * P * U) i j - ((x i + x j) / 2) * (Uᵀ * D * U) i j)]
      · positivity
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, row_square D U hD hV]
      linarith only [h]

end Rows

section Thermal
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem cut {a C : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (m : ℕ) :
    a ≤ 4 * C ^ 2 + a ^ (m + 1) / (4 * C ^ 2) ^ m := by
  rcases le_total a (4 * C ^ 2) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity), pow_succ' a m]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h m) ha

private theorem row_moment {T U D : Matrix I I ℝ} {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hU : Uᵀ * U = 1) (hV : U * Uᵀ = 1)
    (hT : T = U * diagonal x * Uᵀ) (hD : D.PosSemidef) (n m : ℕ) :
    (∑ i, x i ^ n * ((Uᵀ * D ^ 2 * U) i i) ^ m) ≤
      (T ^ n * D ^ (2 * m)).trace := by
  have h := (hD.pow 2).conjTranspose_mul_mul_same U
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [Matrix.trace_mul_comm, hT, trace_mul_conj_diag_pow U _ x hU hV]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hx i) n)
  have hh := diag_pow_le_pow_diag h m i
  rwa [conj_pow U _ hU hV, ← pow_mul] at hh

omit [DecidableEq I] in
private theorem sum_defect {x : I → ℝ} {z w : ℝ} {n : ℕ}
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n)) :
    (∑ i, (z - x i ^ n) * x i ^ n) = z ^ 2 - w := by
  simp only [sub_mul, ← pow_add, ← two_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← hZ, ← hW, sq]

/-- The error divided by z squared is geometric in m. The order m is free. -/
theorem thermal_rows {T U P D : Matrix I I ℝ} {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hU : Uᵀ * U = 1) (hV : U * Uᵀ = 1)
    (hT : T = U * diagonal x * Uᵀ) (hD : D.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (hP : P.PosSemidef) (hB : (s • T - P).PosSemidef)
    {n : ℕ} (hn : 2 ≤ n) {z w : ℝ} (hZ : z = (T ^ n).trace)
    (hW : w = (T ^ (2 * n)).trace) (m : ℕ) {C : ℝ} (hC : 0 < C)
    (hm : (T ^ n * D ^ (2 * (m + 1))).trace ≤ C ^ (2 * (m + 1)) * z) :
    (∑ i, (z - x i ^ n) * x i ^ (n - 2) *
      (∑ j, if x j ≤ x i then
        (Uᵀ * (P + (1 / 2 : ℝ) • (D * T + T * D)) * U) i j ^ 2 else 0)) ≤
      2 * ((z ^ 2 - w) * (s ^ 2 + 4 * C ^ 2) + z ^ 2 * C ^ 2 / 4 ^ m) := by
  have hz : z = ∑ i, x i ^ n := by rw [hZ,hT,trace_conj_diag_pow U x hU hV]
  have hw : w = ∑ i, x i ^ (2 * n) := by rw [hW,hT,trace_conj_diag_pow U x hU hV]
  have hz0 : 0 ≤ z := hz.symm ▸ Finset.sum_nonneg fun i _ ↦ pow_nonneg (hx i) n
  have hD' : Dᵀ = D := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hD.1
  let v (i : I) := (Uᵀ * D ^ 2 * U) i i
  have hv (i : I) : 0 ≤ v i := by
    unfold v
    rw [← row_square D U hD' hV]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htot : (∑ i, x i ^ n * v i ^ (m + 1)) ≤ C ^ (2 * (m + 1)) * z :=
    (row_moment hx hU hV hT hD n (m + 1)).trans hm
  calc
    _ ≤ ∑ i, 2 * ((z - x i ^ n) * x i ^ n * (s ^ 2 + 4 * C ^ 2) +
        z * (x i ^ n * v i ^ (m + 1)) / (4 * C ^ 2) ^ m) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have ha := pow_nonneg (hx i) n
      have hxi : x i ^ n ≤ z :=
        (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx j) n) hi).trans_eq hz.symm
      have hδ := sub_nonneg.mpr hxi
      have h1 := mul_le_mul_of_nonneg_left (row_charge hx hU hV hT hD' hs hP hB i)
        (mul_nonneg hδ (pow_nonneg (hx i) (n - 2)))
      refine h1.trans ?_
      rw [← mul_assoc _ (2 * x i ^ 2), mul_mul_mul_comm (z - x i ^ n) _ (2:ℝ) _,
        ← pow_add, Nat.sub_add_cancel hn]
      have h2 := mul_le_mul_of_nonneg_left (cut (hv i) hC m) (mul_nonneg hδ ha)
      have h3 := mul_nonneg ha (mul_nonneg ha
        (div_nonneg (pow_nonneg (hv i) (m + 1)) (by positivity : 0 ≤ (4 * C ^ 2)^m)))
      change _ * (s ^ 2 + v i) ≤ _
      rw [mul_div_assoc, mul_div_assoc (x i ^ n)]
      linarith only [h2,h3]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_defect hz hw,
        ← Finset.sum_div, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htot hz0)
        (by positivity : 0 ≤ (4 * C ^ 2)^m)).trans_eq ?_
      rw [mul_pow, pow_mul, pow_succ]
      field_simp

end Thermal

section Wilson
open Aperanton.WilsonEnergy
open Aperanton.WilsonPairs
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
  (trace_gramSlice_pow_pos sum_sq_le_sq_sum)
open Aperanton.CentreFluxSectorTrace4D (gramSlice_posSemidef)

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
  (R : ContUnitaryRep G d) {β : ℝ} [DecidableEq (SliceMode M d K)]

/-- The derivative with respect to log coupling. -/
def insertion (b : ℝ) (k : ℕ) : Matrix (SliceMode M d k) (SliceMode M d k) ℝ :=
  b • gramFactoredDeriv G M R b k

local notation "T" => gramSlice G M R β (K := K)
local notation "D" => temporalEnergy M d K
local notation "B" => insertion G M R β K
local notation "P" => (β • gramSpatialDeriv G M R β K)
local notation "s" => (β * (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ))

omit [T2Space G] [SecondCountableTopology G] in
private theorem derivative_split (hβ : 0 < β) :
    B = P + (1 / 2 : ℝ) • (D * T + T * D) := by
  ext i j
  simp only [insertion, gramFactoredDeriv, gramDegAntiComm, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, temporalEnergy, Matrix.diagonal_mul, Matrix.mul_diagonal, Nat.cast_add,
    sliceModeDeg, totalDegree, Nat.cast_sum]
  field_simp

omit [DecidableEq (SliceMode M d K)] in
private theorem spatial_order (hβ : 0 < β) :
    (P).PosSemidef ∧ (s • T - P).PosSemidef := by
  let o : (Link3D M → G) → ℝ := spatSliceScore G R β K
  let a := (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ)
  have h := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M R (K := K) hβ).2.1
  have ho : Continuous o := continuous_spatSliceScore G M R hβ.le K
  have he : gramSpatialDeriv G M R β K = insGram G M R β (K := K) o := by
    ext i j
    unfold gramSpatialDeriv insGram
    apply integral_congr_ae
    filter_upwards with V
    unfold o
    ring
  rw [he]
  refine ⟨(insGram_posSemidef G M R β ho (fun V ↦ (h V 1).1)).smul hβ.le, ?_⟩
  have hle := insGram_posSemidef G M R β (K := K) (continuous_const.sub ho)
    (fun V ↦ sub_nonneg.mpr (show o V ≤ a from (h V 1).2.1))
  change (insGram G M R β (K := K) (fun V ↦ a - o V)).PosSemidef at hle
  rw [insGram_const_sub G M R β ho a] at hle
  have hle' := hle.smul hβ.le
  rw [smul_sub, smul_smul] at hle'
  rw [mul_assoc β]
  exact hle'

/-- Thermal cost of the spatial and temporal parts at a free moment order m. -/
def cost (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β z w : ℝ) (m : ℕ) : ℝ :=
  let C := β * (2 * (d : ℝ) + 1) * (Fintype.card (Link3D M) : ℝ) + ((2 * (m + 1) : ℕ) : ℝ)
  2 * ((z ^ 2 - w) * ((β * (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ)) ^ 2 +
    4 * C ^ 2) + z ^ 2 * C ^ 2 / 4 ^ m)

/-- Control of both the diagonal entries and the triangular rows of the Wilson
derivative. The degree cutoff has disappeared from the right except through
the two traces. -/
theorem wilson_rows (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n)
    {x : SliceMode M d K → ℝ} (hx : ∀ i, 0 ≤ x i) {U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ}
    (hU : Uᵀ * U = 1) (hV : U * Uᵀ = 1) (hT : T = U * diagonal x * Uᵀ) (m : ℕ) :
    (∀ i, 0 ≤ (Uᵀ * B * U) i i) ∧
    (∑ i, ((T ^ n).trace - x i ^ n) * x i ^ (n - 2) *
      (∑ j, if x j ≤ x i then (Uᵀ * B * U) i j ^ 2 else 0)) ≤
      cost M d β (T ^ n).trace (T ^ (2 * n)).trace m := by
  let : NeZero n := ⟨by omega⟩
  have hD : (D).PosSemidef := Matrix.PosSemidef.diagonal totalDegree_nonneg
  obtain ⟨hp,hp'⟩ := spatial_order G M R (K := K) hβ
  rw [derivative_split G M R hβ]
  constructor
  · intro i
    rw [anti_entry hU hV hT]
    have h1 := hp.conjTranspose_mul_mul_same U
    have h2 := hD.conjTranspose_mul_mul_same U
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
    exact add_nonneg h1.diag_nonneg (mul_nonneg
      (div_nonneg (add_nonneg (hx i) (hx i)) two_pos.le) h2.diag_nonneg)
  · exact thermal_rows hx hU hV hT hD (by positivity) hp hp' hn rfl rfl m
      (by positivity) (trace_temporalEnergy_pow_le G R hβ.le M n (2 * (m + 1)))


private theorem row_squares {I : Type*} [Fintype I] {x : I → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hx : ∀ i, 0 ≤ x i) {z : ℝ} (hz : z = ∑ i, x i ^ n)
    (F : Matrix I I ℝ) (hF : ∀ i, 0 ≤ F i i) :
    (∑ i, ∑ j, (x i * x j) ^ (n - 2) * (x j * F i i - x i * F j j) ^ 2) / 2 ≤
      ∑ i, (z - x i ^ n) * x i ^ (n - 2) *
        (∑ j, if x j ≤ x i then F i j ^ 2 else 0) := by
  rw [← diagonal_variance hn x (fun i ↦ F i i), ← hz]
  have hlo := sum_sq_le_sq_sum Finset.univ (fun i ↦ x i ^ (n - 1) * F i i)
    (fun i _ ↦ mul_nonneg (pow_nonneg (hx i) _) (hF i))
  refine (sub_le_sub_left hlo _).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hui : x i ^ n ≤ z :=
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx j) n) hi).trans_eq hz.symm
  have hj : F i i ^ 2 ≤ ∑ j, if x j ≤ x i then F i j ^ 2 else 0 := by
    simpa using (Finset.single_le_sum (f := fun j ↦ if x j ≤ x i then F i j ^ 2 else 0)
      (fun _ _ ↦ by split <;> positivity) hi)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hj
    (mul_nonneg (sub_nonneg.mpr hui) (pow_nonneg (hx i) (n - 2))))
  rw [mul_pow, ← pow_mul, show (n - 1) * 2 = n + (n - 2) by omega, pow_add]
  ring

/-- Diagonal energy differences of the interacting Wilson transfer matrix. -/
theorem diagonal_differences (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n)
    {x : SliceMode M d K → ℝ} (hx : ∀ i, 0 ≤ x i) {U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ}
    (hU : Uᵀ * U = 1) (hV : U * Uᵀ = 1) (hT : T = U * diagonal x * Uᵀ) (m : ℕ) :
    (∑ i, ∑ j, (x i * x j) ^ (n - 2) *
      (x j * (Uᵀ * B * U) i i - x i * (Uᵀ * B * U) j j) ^ 2) / 2 ≤
      cost M d β (T ^ n).trace (T ^ (2 * n)).trace m := by
  have hz : (T ^ n).trace = ∑ i, x i ^ n := by rw [hT,trace_conj_diag_pow U x hU hV]
  obtain ⟨hdiag,hrow⟩ := wilson_rows G M R hβ hn hx hU hV hT m
  exact (row_squares hn hx hz _ hdiag).trans hrow

/-- Second moment of the diagonal logarithmic energies in the whole ensemble. -/
theorem diagonal_second (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n)
    {x : SliceMode M d K → ℝ} (hx : ∀ i, 0 ≤ x i) {U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ}
    (hU : Uᵀ * U = 1) (hV : U * Uᵀ = 1) (hT : T = U * diagonal x * Uᵀ) :
    (∑ i, x i ^ (n - 2) * (Uᵀ * B * U) i i ^ 2) / (T ^ n).trace ≤
      2 * (s ^ 2 + (β * (2 * (d : ℝ) + 1) * (Fintype.card (Link3D M) : ℝ) + 2) ^ 2) := by
  let : NeZero n := ⟨by omega⟩
  have hD : (D).PosSemidef := Matrix.PosSemidef.diagonal totalDegree_nonneg
  have hD' : (D)ᵀ = D := Matrix.diagonal_transpose _
  obtain ⟨hp,hp'⟩ := spatial_order G M R (K := K) hβ
  have hz := trace_gramSlice_pow_pos G R hβ.le M (K := K) (NeZero.pos n)
  have hZ : (T ^ n).trace = ∑ i, x i ^ n := by rw [hT,trace_conj_diag_pow U x hU hV]
  have hm := row_moment hx hU hV hT hD n 1
  rw [mul_one] at hm
  simp only [pow_one] at hm
  have hsum := hm.trans (trace_temporalEnergy_pow_le G R hβ.le M n 2)
  rw [derivative_split G M R hβ,div_le_iff₀ hz]
  calc
    _ ≤ ∑ i, 2 * (x i ^ n * s ^ 2 + x i ^ n * (Uᵀ * (D) ^ 2 * U) i i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have h := row_charge hx hU hV hT hD' (by positivity) hp hp' i
      have h1 := Finset.single_le_sum (f := fun j ↦ if x j ≤ x i then
        (Uᵀ * (P + (1 / 2 : ℝ) • (D * T + T * D)) * U) i j ^ 2 else 0)
        (fun _ _ ↦ by split <;> positivity) hi
      rw [ite_eq_left le_rfl] at h1
      refine (mul_le_mul_of_nonneg_left (h1.trans h) (pow_nonneg (hx i) (n - 2))).trans_eq ?_
      rw [← mul_assoc, mul_left_comm (x i ^ (n - 2)) 2, ← pow_add, Nat.sub_add_cancel hn]
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← hZ]
      rw [Nat.cast_ofNat] at hsum
      linarith only [hsum]

/-- Signed contribution of two insertions, compared before taking magnitudes. -/
theorem signed_insertions (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (B * powDeriv T B (n - 1)).trace / (T ^ n).trace -
      (B * powDeriv T B (2 * n - 1)).trace / (T ^ (2 * n)).trace ≤
      2 * ((n : ℝ) - 1) * cost M d β (T ^ n).trace (T ^ (2 * n)).trace m /
        (T ^ n).trace ^ 2 := by
  have ht := gramSlice_posSemidef G (Ms := M) R β (K := K)
  obtain ⟨U,hU,hV,hT⟩ := exists_frame T ht.1
  let x := ht.1.eigenvalues
  have hx : ∀ i, 0 ≤ x i := ht.eigenvalues_nonneg
  let z := (T ^ n).trace
  let w := (T ^ (2 * n)).trace
  have hz : 0 < z := trace_gramSlice_pow_pos G R hβ.le M (by omega)
  have hw : 0 < w := trace_gramSlice_pow_pos G R hβ.le M (by omega)
  have hZ : z = ∑ i, x i ^ n := by unfold z; rw [hT,trace_conj_diag_pow U x hU hV]
  have hW : w = ∑ i, x i ^ (2 * n) := by unfold w; rw [hT,trace_conj_diag_pow U x hU hV]
  have hxz (i : SliceMode M d K) : x i ^ n ≤ z :=
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx j) n) (Finset.mem_univ i)).trans_eq hZ.symm
  have hwz : w ≤ z ^ 2 := by
    rw [hZ,hW]
    simp_rw [Nat.mul_comm 2 n,pow_mul]
    exact sum_sq_le_sq_sum _ _ (fun i _ ↦ pow_nonneg (hx i) n)
  have hB : (B)ᵀ = B := by
    have h := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M R (K := K) hβ).2.2.1
    unfold insertion
    rw [Matrix.transpose_smul, ← Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
  have hrow := (wilson_rows G M R hβ hn hx hU hV hT m).2
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h := (signed_sum_relative_tri hn hx hz hw.le hxz hwz _ (rotated_symm U B hB)).trans
    (mul_le_mul_of_nonneg_left hrow
      (mul_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hn')) (div_nonneg hw.le hz.le)))
  have he (p : ℕ) : (B * powDeriv T B (p - 1)).trace =
      ∑ i, ∑ j, pair p (x i) (x j) * (Uᵀ * B * U) i j ^ 2 := by
    rw [hT]
    exact trace_powDeriv_pairs U B x hU hV hB p
  simp only [sub_mul, mul_assoc w, mul_assoc z, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← he] at h
  change _ / z - _ / w ≤ 2 * ((n : ℝ) - 1) * cost M d β z w m / z ^ 2
  rw [div_sub_div _ _ hz.ne' hw.ne',div_le_iff₀ (mul_pos hz hw)]
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · ring
  change 2 * _ * (w / z) * cost M d β z w m = _
  field_simp

/-- The connected two-insertion estimate for the interacting Wilson measure,
including the squared means of both ensembles. -/
theorem connected_wilson (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    let z := (T ^ n).trace
    let w := (T ^ (2 * n)).trace
    ((B * powDeriv T B (n - 1)).trace / z -
        (n : ℝ) * ((B * T ^ (n - 1)).trace / z) ^ 2) -
      ((B * powDeriv T B (2 * n - 1)).trace / w -
        2 * (n : ℝ) * ((B * T ^ (2 * n - 1)).trace / w) ^ 2) ≤
      2 * ((n : ℝ) - 1) * cost M d β z w m / z ^ 2 +
        (1 - w / z ^ 2) *
          (2 * (s ^ 2 + (β * (2 * (d : ℝ) + 1) * (Fintype.card (Link3D M) : ℝ) + 2) ^ 2)) := by
  intro z w
  have ht := gramSlice_posSemidef G (Ms := M) R β (K := K)
  obtain ⟨U,hU,hV,hT⟩ := exists_frame T ht.1
  let x := ht.1.eigenvalues
  have hx : ∀ i, 0 ≤ x i := ht.eigenvalues_nonneg
  have hz : 0 < z := trace_gramSlice_pow_pos G R hβ.le M (by omega)
  have hw : 0 < w := trace_gramSlice_pow_pos G R hβ.le M (by omega)
  have hZ : z = ∑ i, x i ^ n := by unfold z; rw [hT,trace_conj_diag_pow U x hU hV]
  have hW : w = ∑ i, x i ^ (2 * n) := by unfold w; rw [hT,trace_conj_diag_pow U x hU hV]
  have hB : (B)ᵀ = B := by
    have h := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M R (K := K) hβ).2.2.1
    unfold insertion
    rw [Matrix.transpose_smul, ← Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
  obtain ⟨h0,hJ⟩ := wilson_rows G M R hβ hn hx hU hV hT m
  have hR := diagonal_second G M R hβ (show 2 ≤ 2 * n by omega) hx hU hV hT
  have hh := WilsonConnected.connected_trace_le hn hx hz hw hZ hW U B hU hV hB h0 hJ hR
  rw [← hT] at hh
  exact hh

end Wilson

end
end Aperanton.WilsonRows

