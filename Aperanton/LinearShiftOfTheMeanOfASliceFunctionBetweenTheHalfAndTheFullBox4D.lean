/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
import Aperanton.SpatialSectorExchangeAndNeutralDoubling4D
import Aperanton.CentreFluxSectorTrace4D

/-!
# The shift of the mean of a slice function between the half box and the full box

Namespace `Aperanton.LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D`.

For a continuous gauge-invariant function `o` of the links of ONE time slice with `0 ≤ o ≤ c`,
the Wilson means of `o` at any slice of the circle `2L` and at any slice of the circle `L` (an
even `L`, the same spatial sides) differ by at most `c (exp A - 1)`, `A` the comparison of the
two circles; and the mean on the circle `2L` is at most `exp A` times the mean on the circle
`L`. The bound is LINEAR in `exp A - 1`, with the supremum of the function and no covariance.

* `transpose_mul_self_pow_succ`, `trace_transpose_mul_self_pow`, `trace_gram_mul_pow_succ`,
  `transpose_pow_mul_mul_pow_mul`: the algebra of `G = Rᵀ R`, `N = R Rᵀ` and `Y = Bᵀ B`.
* `trace_gram_mul_pow_le`: `tr (Y G ^ (4j+3)) ≤ tr (G ^ (2j+2)) tr (Y G ^ (2j+1))` for
  `G = Rᵀ R`, `Y = Bᵀ B` (one use of `frobenius_mul_le`).
* `exists_transpose_mul_self_of_posSemidef`: a positive semidefinite real matrix is `Rᵀ R`.
* `trace_mul_pow_le_of_posSemidef`, `trace_mul_pow_nonneg_of_posSemidef`,
  `trace_pow_double_le_sq`: the same for positive semidefinite `G`, `Y`; `0 ≤ tr (Y G ^ (2j+1))`;
  `tr (G ^ (4j+4)) ≤ tr (G ^ (2j+2)) ^ 2`.
* `trace_mul_pow_even_le_of_posSemidef`: `tr (Y G ^ (4h)) ≤ tr (G ^ (2h)) tr (Y G ^ (2h))` for a
  symmetric `G` and a positive semidefinite `Y` (an insertion against whole steps).
* `abs_trace_shift_le`: for positive semidefinite `G`, `Y` and `c G - Y`,
  `|tr (Y G ^ (4j+3)) / tr (G ^ (4j+4)) - tr (Y G ^ (2j+1)) / tr (G ^ (2j+2))| ≤
    c (tr (G ^ (2j+2)) ^ 2 / tr (G ^ (4j+4)) - 1)`.
* `insGram_const_sub`, `polyExpect_slice_eq_trace`: the insertion of `c - o` is `c G` less the
  insertion of `o`; the mean of a slice function in the polynomial model is
  `tr (insGram o * G ^ (L-1)) / tr (G ^ L)`.
* `poly_slice_mean_le`, `poly_slice_shift_abs_le`: the two statements at every truncation of the
  polynomial model.
* `tendsto_trace_sq_div_trace_double`: `tr (G ^ L) ^ 2 / tr (G ^ (2L))` tends to
  `exp (exactAxis0Defect G R β L Ms)`.
* `wilson_slice_mean_le_exp_mul`, `wilson_slice_shift_abs_le`: the two statements at Wilson's
  measure of `charPlaq G R`, every `β ≥ 0`, every spatial box, every even `L`.
* `swapDefect_slice_mean_le_exp_mul`, `swapDefect_slice_shift_abs_le`: at the side `2N` with the
  slice `slice4 N`, where `cons4 (2N) (slice4 N)` is the half box and `cons4 (4N) (slice4 N)` the
  full box of the side `2N`, with `swapDefect4D G (charPlaq G R) β (2N)`.
* `wilson_slice_family_shift_abs_le`, `swapDefect_slice_family_shift_abs_le`: for a finite
  family of slice terms with suprema `c i`, the sum of the means on the circle `2L` (two slices
  for each term) less twice the sum of the means on the circle `L` is at most
  `2 (∑ c i) (exp A - 1)`: (number of terms) times (supremum) times the comparison.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D
open Aperanton.WilsonSlabCluster4D Aperanton.TraceRung
open Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D (frobenius_mul_le)
open Aperanton.CentreFluxSectorTrace4D (gramSlice_posSemidef)
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D (insGram_posSemidef)

noncomputable section

/-! ## Part 0. Two facts about real numbers -/

/-- The normalised form of the upward bound. -/
lemma mean_le_real {z2 z4 n2 n4 : ℝ} (hz2 : 0 < z2) (hz4 : 0 < z4) (ha : n4 ≤ z2 * n2) :
    n4 / z4 ≤ z2 ^ 2 / z4 * (n2 / z2) := by
  have h1 : z2 ^ 2 / z4 * z4 = z2 ^ 2 := div_mul_cancel₀ _ hz4.ne'
  have h2 : n2 / z2 * z2 = n2 := div_mul_cancel₀ _ hz2.ne'
  have e : z2 ^ 2 / z4 * (n2 / z2) * z4 = z2 * n2 := by
    calc z2 ^ 2 / z4 * (n2 / z2) * z4 = z2 ^ 2 / z4 * z4 * (n2 / z2) := by ring
      _ = z2 ^ 2 * (n2 / z2) := by rw [h1]
      _ = z2 * (n2 / z2 * z2) := by ring
      _ = z2 * n2 := by rw [h2]
  rw [div_le_iff₀ hz4, e]
  exact ha

/-- The normalised form of the two-sided bound. -/
lemma shift_real {z2 z4 n2 n4 c : ℝ} (hz2 : 0 < z2) (hz4 : 0 < z4) (hz : z4 ≤ z2 ^ 2)
    (h0 : 0 ≤ n2) (h1 : n2 ≤ c * z2) (ha : n4 ≤ z2 * n2)
    (hb : c * z4 - n4 ≤ z2 * (c * z2 - n2)) :
    |n4 / z4 - n2 / z2| ≤ c * (z2 ^ 2 / z4 - 1) := by
  have hpos : 0 < z4 * z2 := mul_pos hz4 hz2
  have hd : 0 ≤ z2 ^ 2 - z4 := sub_nonneg.mpr hz
  have e1 : n4 / z4 - n2 / z2 = (n4 * z2 - z4 * n2) / (z4 * z2) :=
    div_sub_div _ _ hz4.ne' hz2.ne'
  have e2 : c * (z2 ^ 2 / z4 - 1) = c * z2 * (z2 ^ 2 - z4) / (z4 * z2) := by
    rw [eq_div_iff hpos.ne']
    have h3 : z2 ^ 2 / z4 * z4 = z2 ^ 2 := div_mul_cancel₀ _ hz4.ne'
    linear_combination (c * z2) * h3
  rw [e1, e2, abs_le]
  constructor
  · rw [← neg_div, div_le_div_iff_of_pos_right hpos]
    nlinarith [mul_nonneg h0 hd, mul_le_mul_of_nonneg_left hb hz2.le]
  · rw [div_le_div_iff_of_pos_right hpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hd, mul_le_mul_of_nonneg_right ha hz2.le]

/-! ## Part 1. Finite real matrices -/

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- `(Rᵀ R) ^ (m + 1) = Rᵀ (R Rᵀ) ^ m R`. -/
lemma transpose_mul_self_pow_succ (R : Matrix I I ℝ) (m : ℕ) :
    (Rᵀ * R) ^ (m + 1) = Rᵀ * (R * Rᵀ) ^ m * R := by
  induction m with
  | zero => rw [zero_add, pow_one, pow_zero, Matrix.mul_one]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

/-- The traces of the powers of `Rᵀ R` and of `R Rᵀ` agree. -/
lemma trace_transpose_mul_self_pow (R : Matrix I I ℝ) (m : ℕ) :
    ((Rᵀ * R) ^ (m + 1)).trace = ((R * Rᵀ) ^ (m + 1)).trace := by
  rw [transpose_mul_self_pow_succ, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← pow_succ]

/-- The trace of `Bᵀ B` against a power of `Rᵀ R`, read on `R Rᵀ`. -/
lemma trace_gram_mul_pow_succ (R B : Matrix I I ℝ) (m : ℕ) :
    ((Bᵀ * B) * (Rᵀ * R) ^ (m + 1)).trace =
      ((R * Bᵀ)ᵀ * (R * Rᵀ) ^ m * (R * Bᵀ)).trace := by
  rw [transpose_mul_self_pow_succ, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc Bᵀ, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- For a symmetric `N`: `(N ^ k D)ᵀ (N ^ k D) = Dᵀ N ^ (2k) D`. -/
lemma transpose_pow_mul_mul_pow_mul {N : Matrix I I ℝ} (hN : Nᵀ = N) (D : Matrix I I ℝ)
    (k : ℕ) : (N ^ k * D)ᵀ * (N ^ k * D) = Dᵀ * N ^ (2 * k) * D := by
  rw [Matrix.transpose_mul, Matrix.transpose_pow, hN, two_mul, pow_add]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
/-- The trace of `Xᵀ X` is nonnegative. -/
lemma trace_transpose_mul_self_nonneg (X : Matrix I I ℝ) : 0 ≤ (Xᵀ * X).trace := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- **The upward bound, in factors.** For `G = Rᵀ R` and `Y = Bᵀ B`:
    `tr (Y G ^ (4j+3)) ≤ tr (G ^ (2j+2)) tr (Y G ^ (2j+1))`. -/
theorem trace_gram_mul_pow_le (R B : Matrix I I ℝ) (j : ℕ) :
    ((Bᵀ * B) * (Rᵀ * R) ^ (4 * j + 3)).trace ≤
      ((Rᵀ * R) ^ (2 * j + 2)).trace * ((Bᵀ * B) * (Rᵀ * R) ^ (2 * j + 1)).trace := by
  have hN : (R * Rᵀ)ᵀ = R * Rᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have e4 : 4 * j + 3 = 4 * j + 2 + 1 := by omega
  have e2 : 2 * j + 2 = 2 * j + 1 + 1 := by omega
  have hk : 4 * j + 2 = 2 * (2 * j + 1) := by ring
  have hsplit : (R * Rᵀ) ^ (2 * j + 1) * (R * Bᵀ) =
      (R * Rᵀ) ^ (j + 1) * ((R * Rᵀ) ^ j * (R * Bᵀ)) := by
    rw [← Matrix.mul_assoc ((R * Rᵀ) ^ (j + 1)) ((R * Rᵀ) ^ j) (R * Bᵀ), ← pow_add,
      show j + 1 + j = 2 * j + 1 by omega]
  have hA : ((R * Rᵀ) ^ (j + 1))ᵀ * (R * Rᵀ) ^ (j + 1) = (R * Rᵀ) ^ (2 * j + 1 + 1) := by
    rw [Matrix.transpose_pow, hN, ← pow_add, show j + 1 + (j + 1) = 2 * j + 1 + 1 by omega]
  calc ((Bᵀ * B) * (Rᵀ * R) ^ (4 * j + 3)).trace
      = ((R * Bᵀ)ᵀ * (R * Rᵀ) ^ (4 * j + 2) * (R * Bᵀ)).trace := by
        rw [e4, trace_gram_mul_pow_succ]
    _ = (((R * Rᵀ) ^ (j + 1) * ((R * Rᵀ) ^ j * (R * Bᵀ)))ᵀ *
          ((R * Rᵀ) ^ (j + 1) * ((R * Rᵀ) ^ j * (R * Bᵀ)))).trace := by
        rw [← hsplit, transpose_pow_mul_mul_pow_mul hN, hk]
    _ ≤ (((R * Rᵀ) ^ (j + 1))ᵀ * (R * Rᵀ) ^ (j + 1)).trace *
          (((R * Rᵀ) ^ j * (R * Bᵀ))ᵀ * ((R * Rᵀ) ^ j * (R * Bᵀ))).trace :=
        frobenius_mul_le _ _
    _ = ((Rᵀ * R) ^ (2 * j + 2)).trace * ((Bᵀ * B) * (Rᵀ * R) ^ (2 * j + 1)).trace := by
        rw [hA, transpose_pow_mul_mul_pow_mul hN, trace_gram_mul_pow_succ, e2,
          trace_transpose_mul_self_pow]

/-- For `G = Rᵀ R` and `Y = Bᵀ B`: `0 ≤ tr (Y G ^ (2j+1))`. -/
lemma trace_gram_mul_pow_nonneg (R B : Matrix I I ℝ) (j : ℕ) :
    0 ≤ ((Bᵀ * B) * (Rᵀ * R) ^ (2 * j + 1)).trace := by
  have hN : (R * Rᵀ)ᵀ = R * Rᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [trace_gram_mul_pow_succ, ← transpose_pow_mul_mul_pow_mul hN]
  exact trace_transpose_mul_self_nonneg _

omit [DecidableEq I] in
open scoped MatrixOrder in
/-- A positive semidefinite real matrix is `Rᵀ R`. -/
lemma exists_transpose_mul_self_of_posSemidef {A : Matrix I I ℝ} (hA : A.PosSemidef) :
    ∃ R : Matrix I I ℝ, A = Rᵀ * R := by
  classical
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  refine ⟨R, ?_⟩
  rw [hR, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **The upward bound.** For positive semidefinite `G` and `Y`:
    `tr (Y G ^ (4j+3)) ≤ tr (G ^ (2j+2)) tr (Y G ^ (2j+1))`. With `Y` the insertion of a
    function of one slice and `G` the transfer matrix, the two sides are the totals of the
    insertion on the circles `4j+4` and `2j+2`. -/
theorem trace_mul_pow_le_of_posSemidef {G Y : Matrix I I ℝ} (hG : G.PosSemidef)
    (hY : Y.PosSemidef) (j : ℕ) :
    (Y * G ^ (4 * j + 3)).trace ≤ (G ^ (2 * j + 2)).trace * (Y * G ^ (2 * j + 1)).trace := by
  obtain ⟨R, rfl⟩ := exists_transpose_mul_self_of_posSemidef hG
  obtain ⟨B, rfl⟩ := exists_transpose_mul_self_of_posSemidef hY
  exact trace_gram_mul_pow_le R B j

/-- For positive semidefinite `G` and `Y`: `0 ≤ tr (Y G ^ (2j+1))`. -/
lemma trace_mul_pow_nonneg_of_posSemidef {G Y : Matrix I I ℝ} (hG : G.PosSemidef)
    (hY : Y.PosSemidef) (j : ℕ) : 0 ≤ (Y * G ^ (2 * j + 1)).trace := by
  obtain ⟨R, rfl⟩ := exists_transpose_mul_self_of_posSemidef hG
  obtain ⟨B, rfl⟩ := exists_transpose_mul_self_of_posSemidef hY
  exact trace_gram_mul_pow_nonneg R B j

/-- For a positive semidefinite `G`: `tr (G ^ (4j+4)) ≤ tr (G ^ (2j+2)) ^ 2`. -/
lemma trace_pow_double_le_sq {G : Matrix I I ℝ} (hG : G.PosSemidef) (j : ℕ) :
    (G ^ (4 * j + 4)).trace ≤ (G ^ (2 * j + 2)).trace ^ 2 := by
  have h := trace_mul_pow_le_of_posSemidef hG hG j
  rw [← pow_succ', ← pow_succ'] at h
  rw [sq]
  exact h

/-- **The upward bound against whole steps.** For a symmetric `G` and a positive semidefinite
    `Y`: `tr (Y G ^ (4h)) ≤ tr (G ^ (2h)) tr (Y G ^ (2h))`. -/
theorem trace_mul_pow_even_le_of_posSemidef {G Y : Matrix I I ℝ} (hG : Gᵀ = G)
    (hY : Y.PosSemidef) (h : ℕ) :
    (Y * G ^ (4 * h)).trace ≤ (G ^ (2 * h)).trace * (Y * G ^ (2 * h)).trace := by
  obtain ⟨B, rfl⟩ := exists_transpose_mul_self_of_posSemidef hY
  have hT : (Bᵀ)ᵀ = B := Matrix.transpose_transpose B
  have hread : ∀ k : ℕ, ((Bᵀ * B) * G ^ (2 * k)).trace =
      ((G ^ k * Bᵀ)ᵀ * (G ^ k * Bᵀ)).trace := fun k ↦ by
    rw [transpose_pow_mul_mul_pow_mul hG, hT, Matrix.mul_assoc Bᵀ, Matrix.trace_mul_comm]
  have hsplit : G ^ (2 * h) * Bᵀ = G ^ h * (G ^ h * Bᵀ) := by
    rw [← Matrix.mul_assoc (G ^ h) (G ^ h) Bᵀ, ← pow_add, two_mul]
  have hA : (G ^ h)ᵀ * G ^ h = G ^ (2 * h) := by
    rw [Matrix.transpose_pow, hG, ← pow_add, two_mul]
  calc ((Bᵀ * B) * G ^ (4 * h)).trace
      = ((G ^ h * (G ^ h * Bᵀ))ᵀ * (G ^ h * (G ^ h * Bᵀ))).trace := by
        rw [show 4 * h = 2 * (2 * h) by ring, hread (2 * h), hsplit]
    _ ≤ ((G ^ h)ᵀ * G ^ h).trace * ((G ^ h * Bᵀ)ᵀ * (G ^ h * Bᵀ)).trace :=
        frobenius_mul_le _ _
    _ = (G ^ (2 * h)).trace * ((Bᵀ * B) * G ^ (2 * h)).trace := by rw [hA, hread h]

/-- **The shift of a normalised trace, linear in the purity defect.** For positive
    semidefinite `G`, `Y` and `c G - Y`:

    `|tr (Y G ^ (4j+3)) / tr (G ^ (4j+4)) - tr (Y G ^ (2j+1)) / tr (G ^ (2j+2))| ≤
      c (tr (G ^ (2j+2)) ^ 2 / tr (G ^ (4j+4)) - 1)`. -/
theorem abs_trace_shift_le {G Y : Matrix I I ℝ} (hG : G.PosSemidef) (hY : Y.PosSemidef)
    {c : ℝ} (hcY : (c • G - Y).PosSemidef) (j : ℕ)
    (hz2 : 0 < (G ^ (2 * j + 2)).trace) (hz4 : 0 < (G ^ (4 * j + 4)).trace) :
    |(Y * G ^ (4 * j + 3)).trace / (G ^ (4 * j + 4)).trace -
        (Y * G ^ (2 * j + 1)).trace / (G ^ (2 * j + 2)).trace| ≤
      c * ((G ^ (2 * j + 2)).trace ^ 2 / (G ^ (4 * j + 4)).trace - 1) := by
  have hlin : ∀ m : ℕ, ((c • G - Y) * G ^ m).trace =
      c * (G ^ (m + 1)).trace - (Y * G ^ m).trace := fun m ↦ by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      ← pow_succ']
  have ha := trace_mul_pow_le_of_posSemidef hG hY j
  have hb := trace_mul_pow_le_of_posSemidef hG hcY j
  have h0 := trace_mul_pow_nonneg_of_posSemidef hG hY j
  have h1 := trace_mul_pow_nonneg_of_posSemidef hG hcY j
  have hz := trace_pow_double_le_sq hG j
  rw [hlin (4 * j + 3), hlin (2 * j + 1)] at hb
  rw [hlin (2 * j + 1)] at h1
  exact shift_real hz2 hz4 hz h0 (by linarith) ha hb

end Matrices

/-! ## Part 2. The polynomial model -/

section Model

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The insertion of `c - o` is `c` times the transfer matrix less the insertion of `o`. -/
lemma insGram_const_sub (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o) (c : ℝ) :
    insGram G Ms R β (K := K) (fun V ↦ c - o V) =
      c • gramSlice G Ms R β (K := K) - insGram G Ms R β (K := K) o := by
  funext Γ Δ
  have hf : Continuous fun V : Link3D Ms → G ↦
      avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V :=
    (continuous_avgSliceFeat G R β Γ).mul (continuous_avgSliceFeat G R β Δ)
  have hi1 : Integrable (fun V : Link3D Ms → G ↦
      c * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V)) (sliceHaar3D G Ms) :=
    (continuous_const.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun V : Link3D Ms → G ↦
      avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V) (sliceHaar3D G Ms) :=
    (hf.mul ho).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [insGram, gramSlice, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_sub hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  ring

/-- **The mean of a slice function in the polynomial model**, as a normalised trace: the
    insertion of the function, then `L - 1` steps of the transfer matrix. -/
lemma polyExpect_slice_eq_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V) (p : ZMod L) :
    polyExpect G R β K (cons4 L Ms) (fun U ↦ o (sliceAt p U)) =
      (insGram G Ms R β (K := K) o * (gramSlice G Ms R β (K := K)) ^ (L - 1)).trace /
        ((gramSlice G Ms R β (K := K)) ^ L).trace := by
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn ho.continuousOn
  have hB : ∀ V : Link3D Ms → G, |o V| ≤ B₀ := fun V ↦ by
    have h1 : ‖o V‖ ≤ B₀ := hB₀ V (Set.mem_univ V)
    rwa [Real.norm_eq_abs] at h1
  obtain ⟨so, hso⟩ : ∃ so : SliceObs G Ms, so.toFun = o := ⟨⟨o, ho, hog, B₀, hB⟩, rfl⟩
  have hLpos : 0 < L := NeZero.pos L
  have hlen : (so :: List.replicate (L - 1) (1 : SliceObs G Ms)).length = L := by
    rw [List.length_cons, List.length_replicate]
    omega
  have hslab : ∀ U : Link4D (cons4 L Ms) → G,
      slabFn p (so :: List.replicate (L - 1) 1) U = o (sliceAt p U) := fun U ↦ by
    rw [slabFn_cons, slabFn_replicate_one, mul_one, hso]
  have hins : insOf G Ms R β (K := K) so = insGram G Ms R β (K := K) o := by
    unfold insOf
    rw [hso]
  unfold polyExpect
  simp_rw [← hslab]
  rw [poly_slab_trace G R hβ L Ms p _ hlen, polyPartition4D_eq_trace_pow' G R hβ L Ms,
    List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate, insOf_one, hins]

/-- **The upward bound in the polynomial model.** For a continuous gauge-invariant function
    `o ≥ 0` of one slice and an even `L`: the mean on the circle `2L` is at most
    `tr (G ^ L) ^ 2 / tr (G ^ (2L))` times the mean on the circle `L`. -/
theorem poly_slice_mean_le {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    (h L : ℕ) [NeZero L] [NeZero (2 * L)] (hL : 2 * h = L)
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V)
    (ho0 : ∀ V, 0 ≤ o V) (p : ZMod (2 * L)) (q : ZMod L) :
    polyExpect G R β K (cons4 (2 * L) Ms) (fun U ↦ o (sliceAt p U)) ≤
      ((gramSlice G Ms R β (K := K)) ^ L).trace ^ 2 /
          ((gramSlice G Ms R β (K := K)) ^ (2 * L)).trace *
        polyExpect G R β K (cons4 L Ms) (fun U ↦ o (sliceAt q U)) := by
  rw [polyExpect_slice_eq_trace G R hβ (2 * L) Ms ho hog p,
    polyExpect_slice_eq_trace G R hβ L Ms ho hog q]
  have hLpos : 0 < L := NeZero.pos L
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  subst hL
  have e1 : 2 * (2 * (j + 1)) - 1 = 4 * j + 3 := by omega
  have e2 : 2 * (2 * (j + 1)) = 4 * j + 4 := by omega
  have e3 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have e4 : 2 * (j + 1) = 2 * j + 2 := by omega
  rw [e1, e2, e3, e4]
  have hG : (gramSlice G Ms R β (K := K)).PosSemidef := gramSlice_posSemidef G R β
  have hY : (insGram G Ms R β (K := K) o).PosSemidef := insGram_posSemidef G Ms R β ho ho0
  have hz2 : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * j + 2)).trace := by
    rw [← polyPartition4D_eq_trace_pow' G R hβ (2 * j + 2) Ms]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
  have hz4 : 0 < ((gramSlice G Ms R β (K := K)) ^ (4 * j + 4)).trace := by
    rw [← polyPartition4D_eq_trace_pow' G R hβ (4 * j + 4) Ms]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
  exact mean_le_real hz2 hz4 (trace_mul_pow_le_of_posSemidef hG hY j)

/-- **The shift in the polynomial model, linear in the purity defect.** For a continuous
    gauge-invariant function of one slice with `0 ≤ o ≤ c` and an even `L`: the means on the
    circles `2L` and `L` differ by at most `c (tr (G ^ L) ^ 2 / tr (G ^ (2L)) - 1)`. -/
theorem poly_slice_shift_abs_le {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    (h L : ℕ) [NeZero L] [NeZero (2 * L)] (hL : 2 * h = L)
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V)
    {c : ℝ} (ho0 : ∀ V, 0 ≤ o V) (hoc : ∀ V, o V ≤ c) (p : ZMod (2 * L)) (q : ZMod L) :
    |polyExpect G R β K (cons4 (2 * L) Ms) (fun U ↦ o (sliceAt p U)) -
        polyExpect G R β K (cons4 L Ms) (fun U ↦ o (sliceAt q U))| ≤
      c * (((gramSlice G Ms R β (K := K)) ^ L).trace ^ 2 /
        ((gramSlice G Ms R β (K := K)) ^ (2 * L)).trace - 1) := by
  rw [polyExpect_slice_eq_trace G R hβ (2 * L) Ms ho hog p,
    polyExpect_slice_eq_trace G R hβ L Ms ho hog q]
  have hLpos : 0 < L := NeZero.pos L
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  subst hL
  have e1 : 2 * (2 * (j + 1)) - 1 = 4 * j + 3 := by omega
  have e2 : 2 * (2 * (j + 1)) = 4 * j + 4 := by omega
  have e3 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have e4 : 2 * (j + 1) = 2 * j + 2 := by omega
  rw [e1, e2, e3, e4]
  have hG : (gramSlice G Ms R β (K := K)).PosSemidef := gramSlice_posSemidef G R β
  have hY : (insGram G Ms R β (K := K) o).PosSemidef := insGram_posSemidef G Ms R β ho ho0
  have hcY : (c • gramSlice G Ms R β (K := K) - insGram G Ms R β (K := K) o).PosSemidef := by
    rw [← insGram_const_sub G Ms R β ho c]
    exact insGram_posSemidef G Ms R β (continuous_const.sub ho) fun V ↦ sub_nonneg.mpr (hoc V)
  have hz2 : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * j + 2)).trace := by
    rw [← polyPartition4D_eq_trace_pow' G R hβ (2 * j + 2) Ms]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
  have hz4 : 0 < ((gramSlice G Ms R β (K := K)) ^ (4 * j + 4)).trace := by
    rw [← polyPartition4D_eq_trace_pow' G R hβ (4 * j + 4) Ms]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
  exact abs_trace_shift_le hG hY hcY j hz2 hz4

/-! ## Part 3. Wilson's measure -/

/-- The purity factor of the transfer matrix tends to the exponential of the comparison of the
    circles `L` and `2L`. -/
lemma tendsto_trace_sq_div_trace_double {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (L : ℕ) [NeZero L] [NeZero (2 * L)]
    [∀ K : ℕ, DecidableEq (SliceMode Ms d K)] :
    Tendsto (fun K : ℕ ↦ ((gramSlice G Ms R β (K := K)) ^ L).trace ^ 2 /
        ((gramSlice G Ms R β (K := K)) ^ (2 * L)).trace) atTop
      (𝓝 (Real.exp (exactAxis0Defect G R β L Ms))) := by
  have t1 := tendsto_gram_pow_trace G R hβ L Ms
  have t2 := tendsto_gram_pow_trace G R hβ (2 * L) Ms
  rw [exp_card_time_mul 2 L Ms] at t2
  have hE : 0 < Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) *
      (β * ((d : ℝ) + 1))) := Real.exp_pos _
  have hW1 : 0 < wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) :=
    wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 L Ms)
  have hW2 : 0 < wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) :=
    wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 (2 * L) Ms)
  have tF := (t1.pow 2).div t2 (mul_pos (pow_pos hE 2) hW2).ne'
  have hval : (Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) *
        (β * ((d : ℝ) + 1))) * wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) ^ 2 /
      (Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) ^ 2 *
        wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms)) =
      Real.exp (exactAxis0Defect G R β L Ms) := by
    have h2 : Real.exp (2 * Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms))) =
        wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) ^ 2 := by
      rw [two_mul (Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms))), Real.exp_add,
        Real.exp_log hW1, sq]
    unfold exactAxis0Defect
    rw [Real.exp_sub, h2, Real.exp_log hW2, mul_pow, mul_div_mul_left _ _ (pow_pos hE 2).ne']
  rw [hval] at tF
  exact tF

/-- **The upward bound at Wilson's measure.** For a continuous gauge-invariant function
    `o ≥ 0` of the links of one time slice, every `β ≥ 0`, every spatial box and every even
    `L`: the mean of `o` on the circle `2L` is at most `exp A` times its mean on the circle
    `L`, `A = exactAxis0Defect G R β L Ms` the comparison of the two circles. -/
theorem wilson_slice_mean_le_exp_mul {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h L : ℕ) [NeZero L] [NeZero (2 * L)]
    (hL : 2 * h = L) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V)
    (ho0 : ∀ V, 0 ≤ o V) (p : ZMod (2 * L)) (q : ZMod L) :
    ymExpect4D G (charPlaq G R) β (cons4 (2 * L) Ms) (fun U ↦ o (sliceAt p U)) ≤
      Real.exp (exactAxis0Defect G R β L Ms) *
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ o (sliceAt q U)) := by
  classical
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn ho.continuousOn
  have hB : ∀ V : Link3D Ms → G, |o V| ≤ B₀ := fun V ↦ by
    have h1 : ‖o V‖ ≤ B₀ := hB₀ V (Set.mem_univ V)
    rwa [Real.norm_eq_abs] at h1
  have hc1 : Continuous (fun U : Link4D (cons4 L Ms) → G ↦ o (sliceAt q U)) :=
    ho.comp (continuous_sliceAt q)
  have hc2 : Continuous (fun U : Link4D (cons4 (2 * L) Ms) → G ↦ o (sliceAt p U)) :=
    ho.comp (continuous_sliceAt p)
  have t1 := tendsto_polyExpect G R hβ (cons4 L Ms) hc1 fun U ↦ hB (sliceAt q U)
  have t2 := tendsto_polyExpect G R hβ (cons4 (2 * L) Ms) hc2 fun U ↦ hB (sliceAt p U)
  have tF := tendsto_trace_sq_div_trace_double G R hβ Ms L
  refine le_of_tendsto_of_tendsto t2 (tF.mul t1) (Filter.Eventually.of_forall fun K ↦ ?_)
  exact poly_slice_mean_le G R hβ Ms h L hL ho hog ho0 p q

/-- **The shift of the mean of a slice function at Wilson's measure, linear in the
    comparison.** For a continuous gauge-invariant function of the links of one time slice with
    `0 ≤ o ≤ c`, every `β ≥ 0`, every spatial box and every even `L`: the means of `o` on the
    circles `2L` and `L` differ by at most `c (exp A - 1)`, `A = exactAxis0Defect G R β L Ms`. -/
theorem wilson_slice_shift_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h L : ℕ) [NeZero L] [NeZero (2 * L)]
    (hL : 2 * h = L) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V)
    {c : ℝ} (ho0 : ∀ V, 0 ≤ o V) (hoc : ∀ V, o V ≤ c) (p : ZMod (2 * L)) (q : ZMod L) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * L) Ms) (fun U ↦ o (sliceAt p U)) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ o (sliceAt q U))| ≤
      c * (Real.exp (exactAxis0Defect G R β L Ms) - 1) := by
  classical
  have hB : ∀ V : Link3D Ms → G, |o V| ≤ c := fun V ↦ by
    rw [abs_of_nonneg (ho0 V)]
    exact hoc V
  have hc1 : Continuous (fun U : Link4D (cons4 L Ms) → G ↦ o (sliceAt q U)) :=
    ho.comp (continuous_sliceAt q)
  have hc2 : Continuous (fun U : Link4D (cons4 (2 * L) Ms) → G ↦ o (sliceAt p U)) :=
    ho.comp (continuous_sliceAt p)
  have t1 := tendsto_polyExpect G R hβ (cons4 L Ms) hc1 fun U ↦ hB (sliceAt q U)
  have t2 := tendsto_polyExpect G R hβ (cons4 (2 * L) Ms) hc2 fun U ↦ hB (sliceAt p U)
  have tF := tendsto_trace_sq_div_trace_double G R hβ Ms L
  refine le_of_tendsto_of_tendsto (t2.sub t1).abs ((tF.sub_const 1).const_mul c)
    (Filter.Eventually.of_forall fun K ↦ ?_)
  exact poly_slice_shift_abs_le G R hβ Ms h L hL ho hog ho0 hoc p q

/-- **The upward bound between the half box and the full box of an even side.** At the side
    `2N`, with the slice `slice4 N`: `cons4 (2N) (slice4 N)` is the half box and
    `cons4 (4N) (slice4 N)` the full box of the side `2N`, and the mean of a continuous
    gauge-invariant `o ≥ 0` of one time slice on the full box is at most
    `exp (swapDefect4D G (charPlaq G R) β (2N))` times its mean on the half box. -/
theorem swapDefect_slice_mean_le_exp_mul {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {o : (Link3D (slice4 N) → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D (slice4 N) → G) (V : Link3D (slice4 N) → G),
      o (gauge3D g V) = o V) (ho0 : ∀ V, 0 ≤ o V)
    (p : ZMod (2 * (2 * N))) (q : ZMod (2 * N)) :
    ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
        (fun U ↦ o (sliceAt p U)) ≤
      Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) *
        ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N))
          (fun U ↦ o (sliceAt q U)) := by
  rw [(kernel_box_facts G R hβ N).1]
  exact wilson_slice_mean_le_exp_mul G R hβ (slice4 N) N (2 * N) rfl ho hog ho0 p q

/-- **The shift between the half box and the full box of an even side, linear in the
    comparison.** At the side `2N`, with the slice `slice4 N`: for a continuous
    gauge-invariant function of one time slice with `0 ≤ o ≤ c`, its means on the full box and
    on the half box differ by at most `c (exp (swapDefect4D G (charPlaq G R) β (2N)) - 1)`. -/
theorem swapDefect_slice_shift_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {o : (Link3D (slice4 N) → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D (slice4 N) → G) (V : Link3D (slice4 N) → G),
      o (gauge3D g V) = o V) {c : ℝ} (ho0 : ∀ V, 0 ≤ o V) (hoc : ∀ V, o V ≤ c)
    (p : ZMod (2 * (2 * N))) (q : ZMod (2 * N)) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
          (fun U ↦ o (sliceAt p U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N))
          (fun U ↦ o (sliceAt q U))| ≤
      c * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1) := by
  rw [(kernel_box_facts G R hβ N).1]
  exact wilson_slice_shift_abs_le G R hβ (slice4 N) N (2 * N) rfl ho hog ho0 hoc p q

/-- **A family of slice terms: (number of terms) times (supremum) times the comparison.** For
    finitely many continuous gauge-invariant functions `o i` of one time slice with
    `0 ≤ o i ≤ c i`, each read at two slices `p i`, `p' i` of the circle `2L` and at one slice
    `q i` of the circle `L`: the sum of the means on the circle `2L` less twice the sum of the
    means on the circle `L` is at most `2 (∑ c i) (exp A - 1)` in absolute value,
    `A = exactAxis0Defect G R β L Ms`. -/
theorem wilson_slice_family_shift_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h L : ℕ) [NeZero L] [NeZero (2 * L)]
    (hL : 2 * h = L) {ι : Type*} (s : Finset ι) (o : ι → (Link3D Ms → G) → ℝ)
    (ho : ∀ i ∈ s, Continuous (o i))
    (hog : ∀ i ∈ s, ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o i (gauge3D g V) = o i V)
    (c : ι → ℝ) (ho0 : ∀ i ∈ s, ∀ V, 0 ≤ o i V) (hoc : ∀ i ∈ s, ∀ V, o i V ≤ c i)
    (p p' : ι → ZMod (2 * L)) (q : ι → ZMod L) :
    |∑ i ∈ s, (ymExpect4D G (charPlaq G R) β (cons4 (2 * L) Ms)
            (fun U ↦ o i (sliceAt (p i) U)) +
          ymExpect4D G (charPlaq G R) β (cons4 (2 * L) Ms)
            (fun U ↦ o i (sliceAt (p' i) U)) -
          2 * ymExpect4D G (charPlaq G R) β (cons4 L Ms)
            (fun U ↦ o i (sliceAt (q i) U)))| ≤
      2 * (∑ i ∈ s, c i) * (Real.exp (exactAxis0Defect G R β L Ms) - 1) := by
  calc |∑ i ∈ s, (ymExpect4D G (charPlaq G R) β (cons4 (2 * L) Ms)
              (fun U ↦ o i (sliceAt (p i) U)) +
            ymExpect4D G (charPlaq G R) β (cons4 (2 * L) Ms)
              (fun U ↦ o i (sliceAt (p' i) U)) -
            2 * ymExpect4D G (charPlaq G R) β (cons4 L Ms)
              (fun U ↦ o i (sliceAt (q i) U)))|
      ≤ ∑ i ∈ s, |ymExpect4D G (charPlaq G R) β (cons4 (2 * L) Ms)
              (fun U ↦ o i (sliceAt (p i) U)) +
            ymExpect4D G (charPlaq G R) β (cons4 (2 * L) Ms)
              (fun U ↦ o i (sliceAt (p' i) U)) -
            2 * ymExpect4D G (charPlaq G R) β (cons4 L Ms)
              (fun U ↦ o i (sliceAt (q i) U))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, 2 * c i * (Real.exp (exactAxis0Defect G R β L Ms) - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have h1 := wilson_slice_shift_abs_le G R hβ Ms h L hL (ho i hi) (hog i hi)
          (ho0 i hi) (hoc i hi) (p i) (q i)
        have h2 := wilson_slice_shift_abs_le G R hβ Ms h L hL (ho i hi) (hog i hi)
          (ho0 i hi) (hoc i hi) (p' i) (q i)
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    _ = 2 * (∑ i ∈ s, c i) * (Real.exp (exactAxis0Defect G R β L Ms) - 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]

/-- **A family of slice terms between the half box and the full box of an even side.** At the
    side `2N`, with the slice `slice4 N`: the sum over the family of the means on the full box
    at two slices, less twice the means on the half box at one slice, is at most
    `2 (∑ c i) (exp (swapDefect4D G (charPlaq G R) β (2N)) - 1)` in absolute value. -/
theorem swapDefect_slice_family_shift_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {ι : Type*} (s : Finset ι) (o : ι → (Link3D (slice4 N) → G) → ℝ)
    (ho : ∀ i ∈ s, Continuous (o i))
    (hog : ∀ i ∈ s, ∀ (g : Site3D (slice4 N) → G) (V : Link3D (slice4 N) → G),
      o i (gauge3D g V) = o i V)
    (c : ι → ℝ) (ho0 : ∀ i ∈ s, ∀ V, 0 ≤ o i V) (hoc : ∀ i ∈ s, ∀ V, o i V ≤ c i)
    (p p' : ι → ZMod (2 * (2 * N))) (q : ι → ZMod (2 * N)) :
    |∑ i ∈ s, (ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (fun U ↦ o i (sliceAt (p i) U)) +
          ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (fun U ↦ o i (sliceAt (p' i) U)) -
          2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N))
            (fun U ↦ o i (sliceAt (q i) U)))| ≤
      2 * (∑ i ∈ s, c i) * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1) := by
  rw [(kernel_box_facts G R hβ N).1]
  exact wilson_slice_family_shift_abs_le G R hβ (slice4 N) N (2 * N) rfl s o ho hog c ho0 hoc
    p p' q

end Model

end

end Aperanton.LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D
