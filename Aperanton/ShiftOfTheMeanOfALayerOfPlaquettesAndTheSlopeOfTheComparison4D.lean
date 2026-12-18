/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D
import Aperanton.ClusterTraceInequality
import Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D

/-!
# The mean of one layer of plaquettes between the quarter, the half and the full box, and the
slope of the comparison

Namespace `Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D`.

One layer of the torus `cons4 n Ms` holds the plaquettes of space of one slice and the
plaquettes with a time side over the links of that slice. The mean of the plaquette variables
`β sc(U_p)` of one layer, `layerMean`, is the same at every layer, and `β` times the mean of the
plaquette sum is `n` times it less a constant (`mul_expect_plaqSum_eq_layer`). The mean on the
torus of time extent `4h` is at most `exp A(2h)` times the mean on the torus of time extent `2h`
(the upward bound, the trace inequalities of
`LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D`). This file proves the
other direction, for both kinds of plaquettes, and from the two directions a bound of the
slope of the comparison in the coupling from both sides.

* `excited_weight_scalar`: for nonnegative reals `a i` with the sums `Z₁ = ∑ a i`,
  `Z₂ = ∑ (a i)²`, `Z₄ = ∑ (a i)⁴`, and every index `i`:
  `(a i Z₄ - (a i)³ Z₂) Z₁ ≤ (Z₁² - Z₂) Z₄`.
* `exists_spectral_weights`: for a symmetric `T` and a positive semidefinite `Y` there are
  weights `y i ≥ 0` with `tr (Y T ^ n) = ∑ y i (λ i) ^ n` at every `n`, `λ` the eigenvalues.
* `trace_shift_reverse_le`: THE REVERSE BOUND. For positive semidefinite `T`, `Y` and `k ≤ h`:

  `tr (Y T^(2h-k)) / tr T^(2h) - tr (Y T^(4h-k)) / tr T^(4h)
      ≤ (tr (T^h)² / tr T^(2h) - 1) · tr (Y T^(h-k)) / tr T^h`.

  At `k = 1` it is an insertion in the place of one step (a function of one slice), at `k = 0`
  a positive diagonal weight against whole steps (the plaquettes with a time side).
* `wilson_layerTerm_shift_le`, `wilson_layerMean_shift_le`: at Wilson's measure, every `β ≥ 0`,
  every spatial box `Ms` and every `h ≥ 1`: the mean of one layer on the torus of time extent
  `2h` is at most its mean on the torus of time extent `4h` plus
  `(exp A(h) - 1)` times its mean on the torus of time extent `h`,
  `A(h) = exactAxis0Defect G R β h Ms` the comparison of the time extents `h` and `2h`.
* `wilson_layerTerm_le_exp_mul`, `wilson_layerMean_le_exp_mul`: the upward bound for one layer.
* `mul_meanAction_shift_eq`: `β (2 ⟨S⟩_{2h} - ⟨S⟩_{4h}) = 4h (layerMean (2h) - layerMean (4h))`,
  `S` the plaquette sum; the left side is `β` times the derivative of
  `exactAxis0Defect G R · (2h) Ms`.
* `mul_slope_le_of_quarter`, `neg_le_mul_slope_of_half`: the two bounds of that derivative.
* `defectSlope_le_of_quarter_box`, `neg_le_defectSlope_of_half_box`: at the boxes of an even
  side `2N` and `β > 0`: with `c` the number of plaquettes of one layer of the slice `slice4 N`,

  `-4N (2d+1) c (exp A(β; 2N) - 1) ≤ defectSlope (charPlaq G R) β (2N)
      ≤ 4N (2d+1) c (exp A₀(β; N) - 1)`,

  `A(β; 2N) = swapDefect4D G (charPlaq G R) β (2N)` and
  `A₀(β; N) = exactAxis0Defect G R β N (slice4 N)` the comparison of the quarter box
  `cons4 N (slice4 N)` and the half box `cons4 (2N) (slice4 N)`.
* `tiltSlope_zero_shift_le_of_quarter_box`: the slope at tilt zero of the stapled step from the
  side `4N` at `b + δ` to the side `2N` at `b` is at most the slope at tilt zero at the same
  coupling, plus `δ · 4N (2d+1) c (exp A₀(b; N) - 1)`, plus the difference of the means of the
  conditional dressing: the term `δ · defectSlope` of
  `tiltSlope_zero_shift_eq_sameCoupling_add_defectSlope_add_condFluctDress` bounded from above.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WilsonSlabCluster4D Aperanton.WordVarianceCluster4D
open Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D
open Aperanton.CentreFluxSectorTrace4D (gramSlice_posSemidef)
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D (insGram_posSemidef)
open Aperanton.ClusterTrace (spectral_data)

noncomputable section

/-! ## Part 0. Real numbers -/

/-- For nonnegative reals the sum of the squares is at most the square of the sum. -/
lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  calc ∑ i ∈ s, a i ^ 2 ≤ ∑ i ∈ s, a i * ∑ j ∈ s, a j :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum ha hi) (ha i hi)
    _ = (∑ i ∈ s, a i) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- **The scalar inequality of the reverse bound.** For nonnegative reals `a i` and every index
    `i`: `(a i Z₄ - (a i)³ Z₂) Z₁ ≤ (Z₁² - Z₂) Z₄`, with `Z₁ = ∑ a`, `Z₂ = ∑ a²`, `Z₄ = ∑ a⁴`.
    An index that carries at most half of `Z₁` has `a i Z₁ ≤ Z₁² - Z₂`; an index that carries
    more is the largest, and then `Z₄ ≤ (a i)² Z₂`. -/
theorem excited_weight_scalar {I : Type*} [Fintype I] (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (i : I) :
    (a i * ∑ j, a j ^ 4 - a i ^ 3 * ∑ j, a j ^ 2) * ∑ j, a j ≤
      ((∑ j, a j) ^ 2 - ∑ j, a j ^ 2) * ∑ j, a j ^ 4 := by
  classical
  have hi0 := ha i
  have hZ2n : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j)
  have hZ4n : 0 ≤ ∑ j, a j ^ 4 := Finset.sum_nonneg fun j _ ↦ pow_nonneg (ha j) 4
  have hZ1i : a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)
  have hZ1n : 0 ≤ ∑ j, a j := hi0.trans hZ1i
  have hZ12 : ∑ j, a j ^ 2 ≤ (∑ j, a j) ^ 2 := sum_sq_le_sq_sum Finset.univ a fun j _ ↦ ha j
  have hrest1 : a i + ∑ j ∈ Finset.univ.erase i, a j = ∑ j, a j :=
    Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
  have hrest2 : a i ^ 2 + ∑ j ∈ Finset.univ.erase i, a j ^ 2 = ∑ j, a j ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun j ↦ a j ^ 2) (Finset.mem_univ i)
  have hrestsq : ∑ j ∈ Finset.univ.erase i, a j ^ 2 ≤
      (∑ j ∈ Finset.univ.erase i, a j) ^ 2 := sum_sq_le_sq_sum _ a fun j _ ↦ ha j
  generalize hZ1 : ∑ j, a j = Z1 at *
  generalize hZ2 : ∑ j, a j ^ 2 = Z2 at *
  generalize hZ4 : ∑ j, a j ^ 4 = Z4 at *
  by_cases hcase : 2 * a i ≤ Z1
  · have hr : ∑ j ∈ Finset.univ.erase i, a j = Z1 - a i := by linarith
    rw [hr] at hrestsq
    have hkey : a i * Z1 ≤ Z1 ^ 2 - Z2 := by
      nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hcase)]
    have h1 : a i * Z1 * Z4 ≤ (Z1 ^ 2 - Z2) * Z4 := mul_le_mul_of_nonneg_right hkey hZ4n
    have h2 : 0 ≤ a i ^ 3 * Z2 * Z1 :=
      mul_nonneg (mul_nonneg (pow_nonneg hi0 3) hZ2n) hZ1n
    nlinarith [h1, h2]
  · have hcase := not_le.mp hcase
    have hmax : ∀ j, a j ≤ a i := fun j ↦ by
      by_cases hji : j = i
      · rw [hji]
      · have hj : a j ≤ ∑ k ∈ Finset.univ.erase i, a k :=
          Finset.single_le_sum (fun k _ ↦ ha k)
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        linarith
    have hZ4le : Z4 ≤ a i ^ 2 * Z2 := by
      rw [← hZ4, ← hZ2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h2 : a j ^ 2 ≤ a i ^ 2 := pow_le_pow_left₀ (ha j) (hmax j) 2
      calc a j ^ 4 = a j ^ 2 * a j ^ 2 := by ring
        _ ≤ a i ^ 2 * a j ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h3 : a i * Z4 - a i ^ 3 * Z2 ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hZ4le hi0]
    have hneg : (a i * Z4 - a i ^ 3 * Z2) * Z1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h3 hZ1n
    have hpos : 0 ≤ (Z1 ^ 2 - Z2) * Z4 := mul_nonneg (sub_nonneg.mpr hZ12) hZ4n
    linarith

/-- The normalised form of the reverse bound. -/
lemma shift_reverse_real {z1 z2 z4 n1 n2 n4 : ℝ} (hz1 : 0 < z1) (hz2 : 0 < z2) (hz4 : 0 < z4)
    (key : (n2 * z4 - n4 * z2) * z1 ≤ (z1 ^ 2 - z2) * z4 * n1) :
    n2 / z2 - n4 / z4 ≤ (z1 ^ 2 / z2 - 1) * (n1 / z1) := by
  have hden : 0 < z2 * z4 * z1 := mul_pos (mul_pos hz2 hz4) hz1
  have h1 : n2 / z2 - n4 / z4 = (n2 * z4 - n4 * z2) * z1 / (z2 * z4 * z1) := by
    rw [div_sub_div _ _ hz2.ne' hz4.ne', div_eq_div_iff (mul_pos hz2 hz4).ne' hden.ne']
    ring
  have h2 : (z1 ^ 2 / z2 - 1) * (n1 / z1) = (z1 ^ 2 - z2) * z4 * n1 / (z2 * z4 * z1) := by
    have h3 : z1 ^ 2 / z2 - 1 = (z1 ^ 2 - z2) / z2 := by
      rw [sub_div, div_self hz2.ne']
    rw [h3, div_mul_div_comm, div_eq_div_iff (mul_pos hz2 hz1).ne' hden.ne']
    ring
  rw [h1, h2]
  exact div_le_div_of_nonneg_right key hden.le

/-! ## Part 1. Finite real matrices -/

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The powers of a matrix in its spectral form. -/
lemma pow_of_spectral {T U : Matrix I I ℝ} {lam : I → ℝ} (hUU : Uᴴ * U = 1)
    (hUU' : U * Uᴴ = 1) (hspec : T = U * diagonal lam * Uᴴ) (n : ℕ) :
    T ^ n = U * diagonal (fun i ↦ lam i ^ n) * Uᴴ := by
  subst hspec
  induction n with
  | zero =>
    have h1 : (diagonal (fun i ↦ lam i ^ 0) : Matrix I I ℝ) = 1 := by simp
    rw [pow_zero, h1, Matrix.mul_one, hUU']
  | succ n ih =>
    have h2 : (diagonal (fun i ↦ lam i ^ n) : Matrix I I ℝ) * diagonal lam =
        diagonal (fun i ↦ lam i ^ (n + 1)) := by
      rw [Matrix.diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun i ↦ (pow_succ (lam i) n).symm)
    calc (U * diagonal lam * Uᴴ) ^ (n + 1)
        = (U * diagonal lam * Uᴴ) ^ n * (U * diagonal lam * Uᴴ) := pow_succ _ n
      _ = U * diagonal (fun i ↦ lam i ^ n) * Uᴴ * (U * diagonal lam * Uᴴ) := by rw [ih]
      _ = U * diagonal (fun i ↦ lam i ^ n) * (Uᴴ * U) * diagonal lam * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ lam i ^ n) * diagonal lam) * Uᴴ := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ lam i ^ (n + 1)) * Uᴴ := by rw [h2]

/-- **The spectral weights of a positive semidefinite matrix.** For a symmetric `T` with the
    eigenvalues `λ i` and a positive semidefinite `Y` there are weights `y i ≥ 0` with
    `tr (Y T ^ n) = ∑ y i (λ i) ^ n` at every `n`. -/
theorem exists_spectral_weights {T : Matrix I I ℝ} (hT : T.IsHermitian) {Y : Matrix I I ℝ}
    (hY : Y.PosSemidef) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧
      ∀ n : ℕ, (Y * T ^ n).trace = ∑ i, y i * hT.eigenvalues i ^ n := by
  obtain ⟨U, hUU, hUU', hspec⟩ := spectral_data T hT
  obtain ⟨lam, hlam⟩ : ∃ lam : I → ℝ, lam = hT.eigenvalues := ⟨_, rfl⟩
  rw [← hlam] at hspec
  refine ⟨fun i ↦ (Uᴴ * Y * U) i i, fun i ↦ (hY.conjTranspose_mul_mul_same U).diag_nonneg,
    fun n ↦ ?_⟩
  rw [← hlam, pow_of_spectral hUU hUU' hspec n]
  have e1 : Y * (U * diagonal (fun i ↦ lam i ^ n) * Uᴴ) =
      Y * U * diagonal (fun i ↦ lam i ^ n) * Uᴴ := by simp only [Matrix.mul_assoc]
  have e2 : Uᴴ * (Y * U * diagonal (fun i ↦ lam i ^ n)) =
      Uᴴ * Y * U * diagonal (fun i ↦ lam i ^ n) := by simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm, e2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]

/-- The trace of `A D A ^ (n - 1)` is the trace of `D A ^ n`. -/
lemma trace_mul_mul_pow_pred (A D : Matrix I I ℝ) {n : ℕ} (hn : 0 < n) :
    (A * D * A ^ (n - 1)).trace = (D * A ^ n).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hn]

/-- **The reverse bound.** For positive semidefinite `T`, `Y` and `k ≤ h`: the normalised trace
    of `Y` against `2h - k` steps is at most the one against `4h - k` steps plus
    `tr (T ^ h) ^ 2 / tr (T ^ (2h)) - 1` times the one against `h - k` steps. Index by index of
    the spectrum it is `excited_weight_scalar` at `a i = (λ i) ^ h`. -/
theorem trace_shift_reverse_le {T Y : Matrix I I ℝ} (hT : T.PosSemidef) (hY : Y.PosSemidef)
    {h k : ℕ} (hk : k ≤ h) (hz1 : 0 < (T ^ h).trace) (hz2 : 0 < (T ^ (2 * h)).trace)
    (hz4 : 0 < (T ^ (2 * (2 * h))).trace) :
    (Y * T ^ (2 * h - k)).trace / (T ^ (2 * h)).trace -
        (Y * T ^ (2 * (2 * h) - k)).trace / (T ^ (2 * (2 * h))).trace ≤
      ((T ^ h).trace ^ 2 / (T ^ (2 * h)).trace - 1) *
        ((Y * T ^ (h - k)).trace / (T ^ h).trace) := by
  have hTh : T.IsHermitian := hT.isHermitian
  obtain ⟨y, hy0, hy⟩ := exists_spectral_weights hTh hY
  have hev : ∀ i, 0 ≤ hTh.eigenvalues i := fun i ↦ hT.eigenvalues_nonneg i
  have htr : ∀ n : ℕ, (T ^ n).trace = ∑ i, hTh.eigenvalues i ^ n :=
    fun n ↦ _root_.Aperanton.trace_pow_eq_sum_eigenvalues_pow T hTh n
  obtain ⟨lam, hlam⟩ : ∃ lam : I → ℝ, lam = hTh.eigenvalues := ⟨_, rfl⟩
  rw [← hlam] at hy hev htr
  have ea2 : ∀ i, lam i ^ (2 * h) = (lam i ^ h) ^ 2 := fun i ↦ by
    rw [← pow_mul]
    congr 1
    ring
  have ea4 : ∀ i, lam i ^ (2 * (2 * h)) = (lam i ^ h) ^ 4 := fun i ↦ by
    rw [← pow_mul]
    congr 1
    ring
  have eb2 : ∀ i, lam i ^ (2 * h - k) = lam i ^ h * lam i ^ (h - k) := fun i ↦ by
    rw [← pow_add]
    congr 1
    omega
  have eb4 : ∀ i, lam i ^ (2 * (2 * h) - k) = (lam i ^ h) ^ 3 * lam i ^ (h - k) := fun i ↦ by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have ha0 : ∀ i, 0 ≤ lam i ^ h := fun i ↦ pow_nonneg (hev i) h
  have hb0 : ∀ i, 0 ≤ lam i ^ (h - k) := fun i ↦ pow_nonneg (hev i) (h - k)
  have hZ1 : (T ^ h).trace = ∑ i, lam i ^ h := htr h
  have hZ2 : (T ^ (2 * h)).trace = ∑ i, (lam i ^ h) ^ 2 := by
    rw [htr (2 * h)]
    exact Finset.sum_congr rfl fun i _ ↦ ea2 i
  have hZ4 : (T ^ (2 * (2 * h))).trace = ∑ i, (lam i ^ h) ^ 4 := by
    rw [htr (2 * (2 * h))]
    exact Finset.sum_congr rfl fun i _ ↦ ea4 i
  have hN1 : (Y * T ^ (h - k)).trace = ∑ i, y i * lam i ^ (h - k) := hy (h - k)
  have hN2 : (Y * T ^ (2 * h - k)).trace = ∑ i, y i * (lam i ^ h * lam i ^ (h - k)) := by
    rw [hy (2 * h - k)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [eb2 i]
  have hN4 : (Y * T ^ (2 * (2 * h) - k)).trace =
      ∑ i, y i * ((lam i ^ h) ^ 3 * lam i ^ (h - k)) := by
    rw [hy (2 * (2 * h) - k)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [eb4 i]
  rw [hZ1] at hz1
  rw [hZ2] at hz2
  rw [hZ4] at hz4
  rw [hN1, hN2, hN4, hZ1, hZ2, hZ4]
  refine shift_reverse_real hz1 hz2 hz4 ?_
  have hper : ∀ i, y i * lam i ^ (h - k) *
        ((lam i ^ h * ∑ j, (lam j ^ h) ^ 4 - (lam i ^ h) ^ 3 * ∑ j, (lam j ^ h) ^ 2) *
          ∑ j, lam j ^ h) ≤
      y i * lam i ^ (h - k) *
        (((∑ j, lam j ^ h) ^ 2 - ∑ j, (lam j ^ h) ^ 2) * ∑ j, (lam j ^ h) ^ 4) := fun i ↦
    mul_le_mul_of_nonneg_left (excited_weight_scalar (fun j ↦ lam j ^ h) ha0 i)
      (mul_nonneg (hy0 i) (hb0 i))
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hper i
  have hL : ((∑ i, y i * (lam i ^ h * lam i ^ (h - k))) * ∑ j, (lam j ^ h) ^ 4 -
        (∑ i, y i * ((lam i ^ h) ^ 3 * lam i ^ (h - k))) * ∑ j, (lam j ^ h) ^ 2) *
        ∑ j, lam j ^ h =
      ∑ i, y i * lam i ^ (h - k) *
        ((lam i ^ h * ∑ j, (lam j ^ h) ^ 4 - (lam i ^ h) ^ 3 * ∑ j, (lam j ^ h) ^ 2) *
          ∑ j, lam j ^ h) := by
    rw [sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hR : ((∑ j, lam j ^ h) ^ 2 - ∑ j, (lam j ^ h) ^ 2) * (∑ j, (lam j ^ h) ^ 4) *
        ∑ i, y i * lam i ^ (h - k) =
      ∑ i, y i * lam i ^ (h - k) *
        (((∑ j, lam j ^ h) ^ 2 - ∑ j, (lam j ^ h) ^ 2) * ∑ j, (lam j ^ h) ^ 4) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hL, hR]
  exact hsum

end Matrices

/-! ## Part 2. One step of one plaquette in the polynomial model -/

section Model

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The traces of the powers of the transfer matrix are positive. -/
lemma trace_gramSlice_pow_pos {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)] {n : ℕ}
    (hn : 0 < n) : 0 < ((gramSlice G Ms R β (K := K)) ^ n).trace := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← polyPartition4D_eq_trace_pow' G R hβ n Ms]
  exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The function of a slice of a step is nonnegative at `β ≥ 0`. -/
lemma stepSlice_nonneg {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (sp : Plaquette3D Ms → ℕ) (V : Link3D Ms → G) :
    0 ≤ stepSlice G R β sp V := by
  unfold stepSlice
  exact Finset.prod_nonneg fun q _ ↦
    pow_nonneg (mul_nonneg hβ (zero_le_one.trans (shiftedChar_bounds G R _).1)) _

/-- The diagonal weight of a layer is positive semidefinite. -/
lemma layerDiag_posSemidef {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ}
    [DecidableEq (SliceMode Ms d K)] (f : Link3D Ms → ℕ) :
    (Matrix.diagonal (layerW (fun (e : Link3D Ms) (n : ℕ) ↦ (n.descFactorial (f e) : ℝ)) :
      SliceMode Ms d K → ℝ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun Γ ↦ by
    unfold layerW
    exact Finset.prod_nonneg fun e _ ↦ Nat.cast_nonneg _

omit [T2Space G] [SecondCountableTopology G] in
/-- The matrix of the step of one plaquette of space: the insertion of its variable. -/
lemma stepMat_oneStep_inr (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) [DecidableEq (SliceMode Ms d K)]
    (q : Plaquette3D Ms) :
    stepMat G Ms R β K (oneStep (Sum.inr q)) =
      insGram G Ms R β (K := K) (stepSlice G R β (Pi.single q 1)) := by
  unfold stepMat
  have h1 : (layerW (fun (e : Link3D Ms) (n : ℕ) ↦
      (n.descFactorial ((oneStep (Sum.inr q) : Step Ms).2 e) : ℝ)) :
        SliceMode Ms d K → ℝ) = fun _ ↦ 1 := by
    funext Γ
    unfold layerW
    exact Finset.prod_eq_one fun e _ ↦ by
      change ((Nat.descFactorial _ 0 : ℕ) : ℝ) = 1
      rw [Nat.descFactorial_zero, Nat.cast_one]
  rw [h1, Matrix.diagonal_one, Matrix.mul_one]
  rfl

omit [T2Space G] [SecondCountableTopology G] in
/-- The matrix of the step of one plaquette with a time side: the transfer matrix times the
    diagonal weight of its link. -/
lemma stepMat_oneStep_inl (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) [DecidableEq (SliceMode Ms d K)]
    (e : Link3D Ms) :
    stepMat G Ms R β K (oneStep (Sum.inl e)) =
      gramSlice G Ms R β (K := K) *
        Matrix.diagonal (layerW (fun (e' : Link3D Ms) (n : ℕ) ↦
          (n.descFactorial ((Pi.single e 1 : Link3D Ms → ℕ) e') : ℝ))) := by
  unfold stepMat
  change insGram G Ms R β (stepSlice G R β (0 : Plaquette3D Ms → ℕ)) * _ = _
  rw [stepSlice_zero, insGram_one]
  rfl

/-- **The reverse bound for one plaquette of the layer, in the polynomial model.** -/
lemma poly_step_shift_reverse_le {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {h : ℕ} (hh : 0 < h) (x : Link3D Ms ⊕ Plaquette3D Ms) :
    (((stepAt (2 * h) 0 (oneStep x)).map (stepMat G Ms R β K)).prod).trace /
          ((gramSlice G Ms R β (K := K)) ^ (2 * h)).trace -
        (((stepAt (2 * (2 * h)) 0 (oneStep x)).map (stepMat G Ms R β K)).prod).trace /
          ((gramSlice G Ms R β (K := K)) ^ (2 * (2 * h))).trace ≤
      (((gramSlice G Ms R β (K := K)) ^ h).trace ^ 2 /
          ((gramSlice G Ms R β (K := K)) ^ (2 * h)).trace - 1) *
        ((((stepAt h 0 (oneStep x)).map (stepMat G Ms R β K)).prod).trace /
          ((gramSlice G Ms R β (K := K)) ^ h).trace) := by
  have hG : (gramSlice G Ms R β (K := K)).PosSemidef := gramSlice_posSemidef G R β
  have hz1 := trace_gramSlice_pow_pos G R hβ Ms (K := K) hh
  have hz2 := trace_gramSlice_pow_pos G R hβ Ms (K := K) (n := 2 * h) (by omega)
  have hz4 := trace_gramSlice_pow_pos G R hβ Ms (K := K) (n := 2 * (2 * h)) (by omega)
  rw [stepAt_prod G Ms R β K (2 * h) 0, stepAt_prod G Ms R β K (2 * (2 * h)) 0,
    stepAt_prod G Ms R β K h 0]
  simp only [pow_zero, Matrix.one_mul, Nat.sub_zero]
  rcases x with e | q
  · rw [stepMat_oneStep_inl G Ms R β K e,
      trace_mul_mul_pow_pred _ _ (show 0 < 2 * h by omega),
      trace_mul_mul_pow_pred _ _ (show 0 < 2 * (2 * h) by omega),
      trace_mul_mul_pow_pred _ _ hh]
    have key := trace_shift_reverse_le hG
      (layerDiag_posSemidef (Ms := Ms) (d := d) (K := K) (Pi.single e 1))
      (Nat.zero_le h) hz1 hz2 hz4
    simpa only [Nat.sub_zero] using key
  · rw [stepMat_oneStep_inr G Ms R β K q]
    exact trace_shift_reverse_le hG
      (insGram_posSemidef G Ms R β (continuous_stepSlice G R β _) (stepSlice_nonneg G R hβ _))
      (show 1 ≤ h from hh) hz1 hz2 hz4

/-- **The upward bound for one plaquette of the layer, in the polynomial model.** -/
lemma poly_step_mean_le {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {h : ℕ} (hh : 0 < h) (x : Link3D Ms ⊕ Plaquette3D Ms) :
    (((stepAt (2 * (2 * h)) 0 (oneStep x)).map (stepMat G Ms R β K)).prod).trace /
        ((gramSlice G Ms R β (K := K)) ^ (2 * (2 * h))).trace ≤
      ((gramSlice G Ms R β (K := K)) ^ (2 * h)).trace ^ 2 /
          ((gramSlice G Ms R β (K := K)) ^ (2 * (2 * h))).trace *
        ((((stepAt (2 * h) 0 (oneStep x)).map (stepMat G Ms R β K)).prod).trace /
          ((gramSlice G Ms R β (K := K)) ^ (2 * h)).trace) := by
  have hG : (gramSlice G Ms R β (K := K)).PosSemidef := gramSlice_posSemidef G R β
  have hz2 := trace_gramSlice_pow_pos G R hβ Ms (K := K) (n := 2 * h) (by omega)
  have hz4 := trace_gramSlice_pow_pos G R hβ Ms (K := K) (n := 2 * (2 * h)) (by omega)
  rw [stepAt_prod G Ms R β K (2 * (2 * h)) 0, stepAt_prod G Ms R β K (2 * h) 0]
  simp only [pow_zero, Matrix.one_mul, Nat.sub_zero]
  refine mean_le_real hz2 hz4 ?_
  rcases x with e | q
  · rw [stepMat_oneStep_inl G Ms R β K e,
      trace_mul_mul_pow_pred _ _ (show 0 < 2 * (2 * h) by omega),
      trace_mul_mul_pow_pred _ _ (show 0 < 2 * h by omega)]
    have hGt : (gramSlice G Ms R β (K := K))ᵀ = gramSlice G Ms R β (K := K) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hG.isHermitian
    have key := trace_mul_pow_even_le_of_posSemidef hGt
      (layerDiag_posSemidef (Ms := Ms) (d := d) (K := K) (Pi.single e 1)) h
    rwa [show 4 * h = 2 * (2 * h) by ring] at key
  · rw [stepMat_oneStep_inr G Ms R β K q]
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    have e1 : 2 * (2 * (j + 1)) - 1 = 4 * j + 3 := by omega
    have e2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have e3 : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [e1, e2, e3]
    exact trace_mul_pow_le_of_posSemidef hG
      (insGram_posSemidef G Ms R β (continuous_stepSlice G R β _) (stepSlice_nonneg G R hβ _)) j

/-! ## Part 3. Wilson's measure: one layer -/

/-- The mean, under Wilson's measure on the torus `cons4 n Ms`, of the variable `β sc(U_p)` of
    the plaquette of the first layer over the index `x`: a link of the slice (the plaquette with
    a time side over it) or a plaquette of the slice. -/
def layerTerm {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (n : ℕ) [NeZero n] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (x : Link3D Ms ⊕ Plaquette3D Ms) : ℝ :=
  ymExpect4D G (charPlaq G R) β (cons4 n Ms)
    (plaqMono G R β (wordIdx (L := n) (stepAt n 0 (oneStep x))))

/-- The mean of the plaquette variables of one layer of the torus `cons4 n Ms`. -/
def layerMean {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (n : ℕ) [NeZero n] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] : ℝ :=
  ∑ x : Link3D Ms ⊕ Plaquette3D Ms, layerTerm G R β n Ms x

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of one layer is the mean of the layer slabs of
    `HilbertSchmidtSlopeAndTwoPointWeld4D`. -/
lemma layerMean_eq_meanE {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m n : ℕ) [NeZero n] (hn : m + 2 = n) :
    layerMean G R β n Ms = meanE G R β n Ms layerSlab (fun _ ↦ 1) m := by
  subst hn
  unfold layerMean layerTerm meanE
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [one_mul, meanWord_layerSlab x m]

/-- The mean of one plaquette variable of the layer lies between `0` and `β (2d + 1)`. -/
lemma layerTerm_nonneg_and_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    [NeZero n] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (x : Link3D Ms ⊕ Plaquette3D Ms) :
    0 ≤ layerTerm G R β n Ms x ∧ layerTerm G R β n Ms x ≤ β * (2 * (d : ℝ) + 1) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hfun : plaqMono G R β (wordIdx (L := n) (stepAt n 0 (oneStep x))) =
      fun U : Link4D (cons4 n Ms) → G ↦
        β * shiftedChar G R (plaquetteHolonomy4D U (layerPlaq n ((0 : ℕ) : ZMod n) x)) := by
    funext U
    exact plaqMono_stepAt G R β n 0 (NeZero.pos n) x U
  unfold layerTerm
  rw [hfun]
  have hc := continuous_plaqVar G R β (layerPlaq n ((0 : ℕ) : ZMod n) x)
  constructor
  · exact ymExpect4D_nonneg G hs β (cons4 n Ms) fun U ↦
      mul_nonneg hβ (zero_le_one.trans (shiftedChar_bounds G R _).1)
  · have h := ymExpect4D_mono G hs β (cons4 n Ms) hc continuous_const fun U ↦
      mul_le_mul_of_nonneg_left (shiftedChar_bounds G R _).2 hβ
    rwa [ymExpect4D_const G hs β (cons4 n Ms)] at h

/-- The mean of one layer is nonnegative. -/
lemma layerMean_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    [NeZero n] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] : 0 ≤ layerMean G R β n Ms :=
  Finset.sum_nonneg fun x _ ↦ (layerTerm_nonneg_and_le G R hβ n Ms x).1

/-- The mean of one layer is at most the number of its plaquettes times `β (2d + 1)`. -/
lemma layerMean_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    [NeZero n] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    layerMean G R β n Ms ≤
      (Fintype.card (Link3D Ms ⊕ Plaquette3D Ms) : ℝ) * (β * (2 * (d : ℝ) + 1)) := by
  unfold layerMean
  calc ∑ x : Link3D Ms ⊕ Plaquette3D Ms, layerTerm G R β n Ms x
      ≤ ∑ _x : Link3D Ms ⊕ Plaquette3D Ms, β * (2 * (d : ℝ) + 1) :=
        Finset.sum_le_sum fun x _ ↦ (layerTerm_nonneg_and_le G R hβ n Ms x).2
    _ = (Fintype.card (Link3D Ms ⊕ Plaquette3D Ms) : ℝ) * (β * (2 * (d : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The reverse bound for one plaquette of the layer, at Wilson's measure.** For every
    `β ≥ 0`, every spatial box `Ms` and every `h ≥ 1`: the mean of the variable of one plaquette
    of the layer on the torus of time extent `2h` is at most its mean on the torus of time
    extent `4h` plus `(exp A - 1)` times its mean on the torus of time extent `h`,
    `A = exactAxis0Defect G R β h Ms` the comparison of the time extents `h` and `2h`. -/
theorem wilson_layerTerm_shift_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h : ℕ) [NeZero h] [NeZero (2 * h)]
    [NeZero (2 * (2 * h))] (x : Link3D Ms ⊕ Plaquette3D Ms) :
    layerTerm G R β (2 * h) Ms x - layerTerm G R β (2 * (2 * h)) Ms x ≤
      (Real.exp (exactAxis0Defect G R β h Ms) - 1) * layerTerm G R β h Ms x := by
  classical
  have hh : 0 < h := NeZero.pos h
  have t1 := tendsto_word_expect G R hβ h Ms (word := stepAt h 0 (oneStep x))
    (stepAt_length h 0 hh (oneStep x))
  have t2 := tendsto_word_expect G R hβ (2 * h) Ms (word := stepAt (2 * h) 0 (oneStep x))
    (stepAt_length (2 * h) 0 (by omega) (oneStep x))
  have t4 := tendsto_word_expect G R hβ (2 * (2 * h)) Ms
    (word := stepAt (2 * (2 * h)) 0 (oneStep x))
    (stepAt_length (2 * (2 * h)) 0 (by omega) (oneStep x))
  have tF := tendsto_trace_sq_div_trace_double G R hβ Ms h
  unfold layerTerm
  refine le_of_tendsto_of_tendsto (t2.sub t4) ((tF.sub_const 1).mul t1)
    (Filter.Eventually.of_forall fun K ↦ ?_)
  exact poly_step_shift_reverse_le G R hβ Ms hh x

/-- **The upward bound for one plaquette of the layer, at Wilson's measure.** The mean on the
    torus of time extent `4h` is at most `exp A` times the mean on the torus of time extent
    `2h`, `A = exactAxis0Defect G R β (2h) Ms`. -/
theorem wilson_layerTerm_le_exp_mul {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h : ℕ) [NeZero h] [NeZero (2 * h)]
    [NeZero (2 * (2 * h))] (x : Link3D Ms ⊕ Plaquette3D Ms) :
    layerTerm G R β (2 * (2 * h)) Ms x ≤
      Real.exp (exactAxis0Defect G R β (2 * h) Ms) * layerTerm G R β (2 * h) Ms x := by
  classical
  have hh : 0 < h := NeZero.pos h
  have t2 := tendsto_word_expect G R hβ (2 * h) Ms (word := stepAt (2 * h) 0 (oneStep x))
    (stepAt_length (2 * h) 0 (by omega) (oneStep x))
  have t4 := tendsto_word_expect G R hβ (2 * (2 * h)) Ms
    (word := stepAt (2 * (2 * h)) 0 (oneStep x))
    (stepAt_length (2 * (2 * h)) 0 (by omega) (oneStep x))
  have tF := tendsto_trace_sq_div_trace_double G R hβ Ms (2 * h)
  unfold layerTerm
  refine le_of_tendsto_of_tendsto t4 (tF.mul t2) (Filter.Eventually.of_forall fun K ↦ ?_)
  exact poly_step_mean_le G R hβ Ms hh x

/-- **The reverse bound for one layer.** `layerMean (2h) - layerMean (4h) ≤
    (exp A(h) - 1) layerMean (h)`. -/
theorem wilson_layerMean_shift_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h : ℕ) [NeZero h] [NeZero (2 * h)]
    [NeZero (2 * (2 * h))] :
    layerMean G R β (2 * h) Ms - layerMean G R β (2 * (2 * h)) Ms ≤
      (Real.exp (exactAxis0Defect G R β h Ms) - 1) * layerMean G R β h Ms := by
  unfold layerMean
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ ↦ wilson_layerTerm_shift_le G R hβ Ms h x

/-- **The upward bound for one layer.** `layerMean (4h) ≤ exp A(2h) · layerMean (2h)`. -/
theorem wilson_layerMean_le_exp_mul {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h : ℕ) [NeZero h] [NeZero (2 * h)]
    [NeZero (2 * (2 * h))] :
    layerMean G R β (2 * (2 * h)) Ms ≤
      Real.exp (exactAxis0Defect G R β (2 * h) Ms) * layerMean G R β (2 * h) Ms := by
  unfold layerMean
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ ↦ wilson_layerTerm_le_exp_mul G R hβ Ms h x

/-! ## Part 4. The slope of the comparison -/

/-- **`β` times the slope of the comparison is `4h` times the shift of the mean of one layer.**
    With `S` the plaquette sum: `β (2 ⟨S⟩_{2h} - ⟨S⟩_{4h}) = 4h (layerMean (2h) - layerMean (4h))`;
    `2 ⟨S⟩_{2h} - ⟨S⟩_{4h}` is the derivative of `exactAxis0Defect G R · (2h) Ms`
    (`hasDerivAt_exactAxis0Defect_and_meanPlaq_diff`). -/
theorem mul_meanAction_shift_eq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h : ℕ) [NeZero h] [NeZero (2 * h)]
    [NeZero (2 * (2 * h))] :
    β * (2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * h) Ms) (plaqSum (charPlaq G R)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * h)) Ms) (plaqSum (charPlaq G R))) =
      4 * (h : ℝ) * (layerMean G R β (2 * h) Ms - layerMean G R β (2 * (2 * h)) Ms) := by
  have hh : 0 < h := NeZero.pos h
  have hE1 := mul_expect_plaqSum_eq_layer G R hβ Ms (2 * h - 2) (2 * h) (by omega)
  have hE2 := mul_expect_plaqSum_eq_layer G R hβ Ms (2 * (2 * h) - 2) (2 * (2 * h)) (by omega)
  rw [← layerMean_eq_meanE G R β Ms (2 * h - 2) (2 * h) (by omega)] at hE1
  rw [← layerMean_eq_meanE G R β Ms (2 * (2 * h) - 2) (2 * (2 * h)) (by omega)] at hE2
  have hcard := card_plaquette_time_mul 2 (2 * h) Ms
  push_cast at hE1 hE2 hcard
  linear_combination 2 * hE1 - hE2 + β * ((d : ℝ) + 1) * hcard

/-- **The slope from above, by the quarter time extent.** `β (2 ⟨S⟩_{2h} - ⟨S⟩_{4h}) ≤
    4h (exp A(h) - 1) layerMean (h)`, `A(h) = exactAxis0Defect G R β h Ms`. -/
theorem mul_slope_le_of_quarter {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h : ℕ) [NeZero h] [NeZero (2 * h)]
    [NeZero (2 * (2 * h))] :
    β * (2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * h) Ms) (plaqSum (charPlaq G R)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * h)) Ms) (plaqSum (charPlaq G R))) ≤
      4 * (h : ℝ) * ((Real.exp (exactAxis0Defect G R β h Ms) - 1) * layerMean G R β h Ms) := by
  rw [mul_meanAction_shift_eq G R hβ Ms h]
  exact mul_le_mul_of_nonneg_left (wilson_layerMean_shift_le G R hβ Ms h) (by positivity)

/-- **The slope from below, by the half time extent.** `-4h (exp A(2h) - 1) layerMean (2h) ≤
    β (2 ⟨S⟩_{2h} - ⟨S⟩_{4h})`, `A(2h) = exactAxis0Defect G R β (2h) Ms`. -/
theorem neg_le_mul_slope_of_half {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h : ℕ) [NeZero h] [NeZero (2 * h)]
    [NeZero (2 * (2 * h))] :
    -(4 * (h : ℝ) * ((Real.exp (exactAxis0Defect G R β (2 * h) Ms) - 1) *
        layerMean G R β (2 * h) Ms)) ≤
      β * (2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * h) Ms) (plaqSum (charPlaq G R)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * h)) Ms) (plaqSum (charPlaq G R))) := by
  rw [mul_meanAction_shift_eq G R hβ Ms h]
  have hup := wilson_layerMean_le_exp_mul G R hβ Ms h
  have h4 : (0 : ℝ) ≤ 4 * (h : ℝ) := by positivity
  have hstep : -((Real.exp (exactAxis0Defect G R β (2 * h) Ms) - 1) *
      layerMean G R β (2 * h) Ms) ≤
      layerMean G R β (2 * h) Ms - layerMean G R β (2 * (2 * h)) Ms := by linarith
  have h5 := mul_le_mul_of_nonneg_left hstep h4
  linarith

/-- At `β > 0` the slope of the comparison of the side `2N` is the difference of the means of
    the plaquette sum on the two boxes `cons4 (2N) (slice4 N)` and `cons4 (4N) (slice4 N)`. -/
lemma defectSlope_eq_meanAction_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] :
    defectSlope (charPlaq G R) β (2 * N) =
      2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (plaqSum (charPlaq G R)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
          (plaqSum (charPlaq G R)) := by
  have h1 := hasDerivAt_swapDefect4D (G := G) (continuous_charPlaq G R) hβ
    (NeZero.pos (2 * N))
  have h2 := (hasDerivAt_exactAxis0Defect_and_meanPlaq_diff G R β (2 * N) (slice4 N)).1
  have hev : (fun x : ℝ ↦ swapDefect4D G (charPlaq G R) x (2 * N)) =ᶠ[𝓝 β]
      fun x : ℝ ↦ exactAxis0Defect G R x (2 * N) (slice4 N) := by
    filter_upwards [Ioi_mem_nhds hβ] with x hx
    exact (kernel_box_facts G R (le_of_lt hx) N).1
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- **The slope of the comparison from above, at the boxes of an even side.** For `β > 0` and
    the side `2N`: `defectSlope (charPlaq G R) β (2N)` is at most `4N (2d + 1) c` times
    `exp A₀ - 1`, with `c` the number of plaquettes of one layer of the slice `slice4 N` and
    `A₀ = exactAxis0Defect G R β N (slice4 N)` the comparison of the quarter box
    `cons4 N (slice4 N)` and the half box `cons4 (2N) (slice4 N)`. -/
theorem defectSlope_le_of_quarter_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] :
    defectSlope (charPlaq G R) β (2 * N) ≤
      4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
          (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
        (Real.exp (exactAxis0Defect G R β N (slice4 N)) - 1) := by
  have hup := mul_slope_le_of_quarter G R hβ.le (slice4 N) N
  rw [← defectSlope_eq_meanAction_shift G R hβ N] at hup
  have hA0 : 0 ≤ Real.exp (exactAxis0Defect G R β N (slice4 N)) - 1 := by
    have h := (kernel_box_facts G R hβ.le N).2.1
    linarith [Real.add_one_le_exp (exactAxis0Defect G R β N (slice4 N))]
  have hLM := layerMean_le G R hβ.le N (slice4 N)
  have hN0 : (0 : ℝ) ≤ 4 * (N : ℝ) := by positivity
  have h2 : β * defectSlope (charPlaq G R) β (2 * N) ≤
      β * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
          (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
        (Real.exp (exactAxis0Defect G R β N (slice4 N)) - 1)) := by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLM hA0) hN0
    linarith
  exact le_of_mul_le_mul_left h2 hβ

/-- **The slope of the comparison from below, at the boxes of an even side.** For `β > 0` and
    the side `2N`: `defectSlope (charPlaq G R) β (2N)` is at least `-4N (2d + 1) c` times
    `exp A - 1`, `A = swapDefect4D G (charPlaq G R) β (2N)`. -/
theorem neg_le_defectSlope_of_half_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] :
    -(4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
          (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
        (Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1)) ≤
      defectSlope (charPlaq G R) β (2 * N) := by
  have hlo := neg_le_mul_slope_of_half G R hβ.le (slice4 N) N
  rw [← defectSlope_eq_meanAction_shift G R hβ N, ← (kernel_box_facts G R hβ.le N).1] at hlo
  have hA0 : 0 ≤ Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1 := by
    have h := (interfaceICrit_swapDefect4D_char G R).hA_nonneg β (2 * N)
    have h' : 0 ≤ swapDefect4D G (charPlaq G R) β (2 * N) := h
    linarith [Real.add_one_le_exp (swapDefect4D G (charPlaq G R) β (2 * N))]
  have hLM := layerMean_le G R hβ.le (2 * N) (slice4 N)
  have hN0 : (0 : ℝ) ≤ 4 * (N : ℝ) := by positivity
  have h2 : β * -(4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
          (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
        (Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1)) ≤
      β * defectSlope (charPlaq G R) β (2 * N) := by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLM hA0) hN0
    linarith
  exact le_of_mul_le_mul_left h2 hβ

/-! ## Part 5. The slope term of the stapled step -/

section Tilt

open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D

/-- **The slope at tilt zero of the stapled step from the side `4N` at `b + δ` to the side `2N`
    at `b`, with its term `δ · defectSlope` bounded by the comparison of the quarter box.** For
    `b > 0`, `δ ≥ 0` and every sharpness `a`: the slope at tilt zero is at most the slope at tilt
    zero of the step at the same coupling `b`, plus `δ · 4N (2d + 1) c (exp A₀ - 1)`,
    `A₀ = exactAxis0Defect G R b N (slice4 N)` and `c` the number of plaquettes of one layer of
    the slice `slice4 N`, plus the difference of the means of the conditional dressing
    (`tiltSlope_zero_shift_eq_sameCoupling_add_defectSlope_add_condFluctDress`). -/
theorem tiltSlope_zero_shift_le_of_quarter_box {d : ℕ} (R : ContUnitaryRep G d) {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 ≤ δ) (a : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] :
    tiltSlope G (charPlaq G R) a (b + δ) b (2 * N) 0 ≤
      tiltSlope G (charPlaq G R) a b b (2 * N) 0 +
        δ * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
            (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
          (Real.exp (exactAxis0Defect G R b N (slice4 N)) - 1)) +
        (2 * ymExpect4D G (charPlaq G R) b (boxHalf4D (2 * N))
              (fun V ↦ ∫ β' in b..(b + δ),
                (condFluctExpect G (Nf := boxHalf4D (2 * (2 * N))) (Nc := boxHalf4D (2 * N))
                  (charPlaq G R) a β' (plaqSum (charPlaq G R)) V - plaqSum (charPlaq G R) V)) -
          ymExpect4D G (charPlaq G R) b (boxFull4D (2 * N))
            (fun W ↦ ∫ β' in b..(b + δ),
              (condFluctExpect G (Nf := boxFull4D (2 * (2 * N))) (Nc := boxFull4D (2 * N))
                (charPlaq G R) a β' (plaqSum (charPlaq G R)) W -
                  plaqSum (charPlaq G R) W))) := by
  have h962 := tiltSlope_zero_shift_eq_sameCoupling_add_defectSlope_add_condFluctDress
    (continuous_charPlaq G R) a b δ (2 * N)
  have hds := mul_le_mul_of_nonneg_left (defectSlope_le_of_quarter_box G R hb N) hδ
  rw [h962]
  exact add_le_add_left (add_le_add_right hds _) _

end Tilt

end Model

end

end Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
