/-
  Aperanton/HilbertSchmidtEnergySplit4D.lean -- THE PARTITION FUNCTION IS SUB-MULTIPLICATIVE IN AN
  EVEN TIME EXTENT, SO THE COST OF ADDED TIME LAYERS DIFFERS BETWEEN THE LONG AND THE SHORT CIRCLE
  BY AT MOST THE DEFECT; AND THE SLOPE BOUND OF THE SWAP DEFECT WITH A MULTIPLE OF THE ADDED-LAYER
  WEIGHT TAKEN OUT OF THE LAYER (ES1 TO ES5).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DM (staked before this module, commit 5b55fb05c1).  2026-12-05.

  `Z(n)` is the Wilson partition function of the torus of time extent `n` over a spatial box.

    ES1 `trace_pow_even_add_le`: for a symmetric real matrix,
        `tr(T^(2a + 2b)) ≤ tr(T^(2a)) tr(T^(2b))`.
    ES2 `wilsonPartition4D_even_add_le`: `Z(2a + 2b) ≤ Z(2a) Z(2b)` for `β ≥ 0`;
        `energy_ratio_le_exp_defect`: `Z(L) Z(2L + 2j) / (Z(2L) Z(L + 2j)) ≤ exp(defect)`, `L = 2h`.
    ES3 `trace_shift_add_smul_sq_le`: HS1 for `Y + κ W`, `W` symmetric, every trace written out;
        `comb_trace_shift_energy_sq_le`: its form for a block and `W = T^(h + 2j)`.
    ES4 `wilson_hilbertSchmidt_energy_shift`: for a combination of slabs of one width, every real
        `t` and `j : ℕ`,
        `(m(2L) - m(L) + t (Z(L) Z(2L + 2j) / (Z(2L) Z(L + 2j)) - 1))^2 ≤
           (Z(L) Z(3L) / Z(2L)^2 - 1) (p - m(L)^2 + 2 t (m(L + 2j) - m(L))
             + t^2 (Z(L + 4j) Z(L) / Z(L + 2j)^2 - 1))`.
    ES5 `mul_defectSlope_le_energy_split`: for `β > 0`, `b + 2 + c = N`, `t ≥ 0`,
        `β · defectSlope s β (2N) ≤ 4N (t (exp(swapDefect4D) - 1) + sqrt(purity factor · C_t))`.

  WHAT THIS IS NOT.  ES5 bounds no covariance and no level rate; no weld to the walk is made.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.HilbertSchmidtEnergySplit4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WilsonSlabCluster4D Aperanton.WordVarianceCluster4D
open Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

noncomputable section

/-! ## Part 0. Facts about real numbers -/

/-- A quotient is at most `C` when the numerator is at most `C` times the denominator. -/
lemma div_le_of_le_mul_pos {A B C : ℝ} (hB : 0 < B) (h : A ≤ C * B) : A / B ≤ C := by
  calc A / B ≤ C * B / B := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hB.le)
    _ = C := by rw [mul_div_assoc, div_self hB.ne', mul_one]

/-- The inequality of ES3 after the division by the two traces. -/
lemma energy_shift_div_form {z1 z2 z3 m1 m2 p mj r1 r2 ruu κ : ℝ} (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hk : (z1 * (m2 * z2 + κ * (r2 * z2)) - z2 * (m1 * z1 + κ * (r1 * z1))) ^ 2 ≤
      (z1 * z3 - z2 ^ 2) * (z1 * (p * z1 + 2 * κ * (mj * (r1 * z1)) + κ ^ 2 * (ruu * z1)) -
        (m1 * z1 + κ * (r1 * z1)) ^ 2)) :
    (m2 - m1 + (κ * r2 - κ * r1)) ^ 2 ≤ (z1 * z3 / z2 ^ 2 - 1) *
      (p - m1 ^ 2 + 2 * (κ * r1) * (mj - m1) + (κ ^ 2 * ruu - (κ * r1) ^ 2)) := by
  have h12 : 0 < (z1 * z2) ^ 2 := pow_pos (mul_pos hz1 hz2) 2
  have hc : z1 * z3 / z2 ^ 2 * z2 ^ 2 = z1 * z3 := div_mul_self_of_ne (pow_pos hz2 2).ne'
  have e1 : (z1 * z3 / z2 ^ 2 - 1) *
      (p - m1 ^ 2 + 2 * (κ * r1) * (mj - m1) + (κ ^ 2 * ruu - (κ * r1) ^ 2)) * (z1 * z2) ^ 2 =
      (z1 * z3 - z2 ^ 2) * (z1 * (p * z1 + 2 * κ * (mj * (r1 * z1)) + κ ^ 2 * (ruu * z1)) -
        (m1 * z1 + κ * (r1 * z1)) ^ 2) := by
    calc (z1 * z3 / z2 ^ 2 - 1) *
          (p - m1 ^ 2 + 2 * (κ * r1) * (mj - m1) + (κ ^ 2 * ruu - (κ * r1) ^ 2)) * (z1 * z2) ^ 2
        = (z1 * z3 / z2 ^ 2 * z2 ^ 2 - z2 ^ 2) *
            ((p - m1 ^ 2 + 2 * (κ * r1) * (mj - m1) + (κ ^ 2 * ruu - (κ * r1) ^ 2)) * z1 ^ 2) := by
          ring
      _ = (z1 * z3 - z2 ^ 2) *
            ((p - m1 ^ 2 + 2 * (κ * r1) * (mj - m1) + (κ ^ 2 * ruu - (κ * r1) ^ 2)) * z1 ^ 2) := by
          rw [hc]
      _ = (z1 * z3 - z2 ^ 2) * (z1 * (p * z1 + 2 * κ * (mj * (r1 * z1)) + κ ^ 2 * (ruu * z1)) -
            (m1 * z1 + κ * (r1 * z1)) ^ 2) := by ring
  have e2 : (m2 - m1 + (κ * r2 - κ * r1)) ^ 2 * (z1 * z2) ^ 2 =
      (z1 * (m2 * z2 + κ * (r2 * z2)) - z2 * (m1 * z1 + κ * (r1 * z1))) ^ 2 := by ring
  have h3 : (m2 - m1 + (κ * r2 - κ * r1)) ^ 2 * (z1 * z2) ^ 2 ≤
      (z1 * z3 / z2 ^ 2 - 1) *
        (p - m1 ^ 2 + 2 * (κ * r1) * (mj - m1) + (κ ^ 2 * ruu - (κ * r1) ^ 2)) *
        (z1 * z2) ^ 2 := by
    rw [e1, e2]
    exact hk
  exact le_of_mul_le_mul_right h3 h12

/-- The constant of the truncation cancels in a quotient of two traces. -/
lemma scale_ratio {x y A B s : ℝ} (hx : 0 < x) (hy : 0 < y) (hB : 0 < B) :
    s / y * (x * y * A / (x * B)) = s * (A / B) := by
  rw [div_mul_div_comm, ← mul_div_assoc,
    div_eq_div_iff (mul_pos hy (mul_pos hx hB)).ne' hB.ne']
  ring

/-- The same for the square of the multiplier. -/
lemma scale_ratio_sq {x y A B s : ℝ} (hx : 0 < x) (hy : 0 < y) (hB : 0 < B) :
    (s / y) ^ 2 * (x * y * y * A / (x * B)) = s ^ 2 * (A / B) := by
  rw [div_pow, div_mul_div_comm, ← mul_div_assoc,
    div_eq_div_iff (mul_pos (pow_pos hy 2) (mul_pos hx hB)).ne' hB.ne']
  ring

/-- The constants of the truncation cancel in the purity factor. -/
lemma pow_ratio_cancel {q W1 W2 W3 : ℝ} (hq : 0 < q) (hW2 : 0 < W2) (L : ℕ) :
    q ^ L * W1 * (q ^ (3 * L) * W3) / (q ^ (2 * L) * W2) ^ 2 - 1 = W1 * W3 / W2 ^ 2 - 1 := by
  rw [pow_mul' q 3 L, pow_mul' q 2 L]
  exact exp_ratio_cancel (pow_pos hq L) hW2

/-- From the multiplier `t (W1 / Wj)` to the multiplier `t`. -/
lemma energy_form_normalize {m1 m2 p mj pref W1 W2 Wj Wk Wu t : ℝ} (h1 : 0 < W1) (hj : 0 < Wj)
    (key : (m2 - m1 + (t * (W1 / Wj) * (Wk / W2) - t * (W1 / Wj) * (Wj / W1))) ^ 2 ≤
      pref * (p - m1 ^ 2 + 2 * (t * (W1 / Wj) * (Wj / W1)) * (mj - m1) +
        ((t * (W1 / Wj)) ^ 2 * (Wu / W1) - (t * (W1 / Wj) * (Wj / W1)) ^ 2))) :
    (m2 - m1 + t * (W1 * Wk / (W2 * Wj) - 1)) ^ 2 ≤
      pref * (p - m1 ^ 2 + 2 * t * (mj - m1) + t ^ 2 * (Wu * W1 / Wj ^ 2 - 1)) := by
  have e1 : t * (W1 / Wj) * (Wj / W1) = t := by
    rw [mul_assoc, div_mul_div_comm, mul_comm W1 Wj, div_self (mul_pos hj h1).ne', mul_one]
  have e2 : t * (W1 / Wj) * (Wk / W2) = t * (W1 * Wk / (W2 * Wj)) := by
    rw [mul_assoc, div_mul_div_comm, mul_comm Wj W2]
  have e3 : (t * (W1 / Wj)) ^ 2 * (Wu / W1) = t ^ 2 * (Wu * W1 / Wj ^ 2) := by
    rw [mul_pow, div_pow, mul_assoc, div_mul_div_comm]
    congr 1
    rw [div_eq_div_iff (mul_pos (pow_pos hj 2) h1).ne' (pow_pos hj 2).ne']
    ring
  rw [e1, e2, e3] at key
  have hl : (m2 - m1 + t * (W1 * Wk / (W2 * Wj) - 1)) ^ 2 =
      (m2 - m1 + (t * (W1 * Wk / (W2 * Wj)) - t)) ^ 2 := by ring
  have hr : pref * (p - m1 ^ 2 + 2 * t * (mj - m1) + t ^ 2 * (Wu * W1 / Wj ^ 2 - 1)) =
      pref * (p - m1 ^ 2 + 2 * t * (mj - m1) + (t ^ 2 * (Wu * W1 / Wj ^ 2) - t ^ 2)) := by ring
  rw [hl, hr]
  exact key

/-- The algebra of ES5. -/
lemma split_slope_real {β s E1 E2 m1 m2 c1 c2 n dd ρ eD t pref Ct : ℝ}
    (hs : s = 2 * E1 - E2) (h1 : β * E1 = 2 * n * m1 - β * dd * c1)
    (h2 : β * E2 = 2 * (2 * n) * m2 - β * dd * c2) (hc : c2 = 2 * c1)
    (hES : (m2 - m1 + t * (ρ - 1)) ^ 2 ≤ pref * Ct) (hρ : ρ ≤ eD) (ht : 0 ≤ t) (hn : 0 ≤ n) :
    β * s ≤ 4 * n * (t * (eD - 1) + Real.sqrt (pref * Ct)) := by
  have hbs : β * s = -(4 * n) * (m2 - m1) := by
    rw [hs]
    have e : β * (2 * E1 - E2) = 2 * (β * E1) - β * E2 := by ring
    rw [e, h1, h2, hc]
    ring
  have habs : |m2 - m1 + t * (ρ - 1)| ≤ Real.sqrt (pref * Ct) := Real.abs_le_sqrt hES
  have hlow := (abs_le.mp habs).1
  have h4 : t * (ρ - 1) ≤ t * (eD - 1) := mul_le_mul_of_nonneg_left (by linarith) ht
  have h3 : -(m2 - m1) ≤ t * (eD - 1) + Real.sqrt (pref * Ct) := by linarith
  rw [hbs]
  calc -(4 * n) * (m2 - m1) = 4 * n * (-(m2 - m1)) := by ring
    _ ≤ 4 * n * (t * (eD - 1) + Real.sqrt (pref * Ct)) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hn)

/-! ## Part 1. Finite matrices (ES1, ES3) -/

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **ES1.** For a symmetric `T`: `tr(T^(2a + 2b)) ≤ tr(T^(2a)) tr(T^(2b))`. -/
theorem trace_pow_even_add_le (T : Matrix I I ℝ) (hT : Tᵀ = T) (a b : ℕ) :
    (T ^ (2 * a + 2 * b)).trace ≤ (T ^ (2 * a)).trace * (T ^ (2 * b)).trace := by
  have hpowT : ∀ k : ℕ, (T ^ k)ᵀ = T ^ k := fun k ↦ by rw [Matrix.transpose_pow, hT]
  have e1 : (T ^ a * T ^ b)ᵀ * (T ^ a * T ^ b) = T ^ (2 * a + 2 * b) := by
    rw [← pow_add, hpowT, ← pow_add]
    congr 1
    ring
  have e2 : (T ^ a)ᵀ * T ^ a = T ^ (2 * a) := by
    rw [hpowT, ← pow_add]
    congr 1
    ring
  have e3 : (T ^ b)ᵀ * T ^ b = T ^ (2 * b) := by
    rw [hpowT, ← pow_add]
    congr 1
    ring
  have key := frobenius_mul_le (T ^ a) (T ^ b)
  rw [e1, e2, e3] at key
  exact key

/-- **ES3.** HS1 for `Y + κ W` with `W` symmetric, every trace written out. -/
theorem trace_shift_add_smul_sq_le (T Y W : Matrix I I ℝ) (hT : Tᵀ = T) (hW : Wᵀ = W) (h : ℕ)
    (κ : ℝ) (hZ : 0 < (T ^ (2 * h)).trace) :
    ((T ^ (2 * h)).trace * ((Y * T ^ (3 * h)).trace + κ * (W * T ^ (3 * h)).trace) -
        (T ^ (4 * h)).trace * ((Y * T ^ h).trace + κ * (W * T ^ h).trace)) ^ 2 ≤
      ((T ^ (2 * h)).trace * (T ^ (6 * h)).trace - (T ^ (4 * h)).trace ^ 2) *
        ((T ^ (2 * h)).trace *
            ((Yᵀ * Y).trace + 2 * κ * (Y * W).trace + κ ^ 2 * (W * W).trace) -
          ((Y * T ^ h).trace + κ * (W * T ^ h).trace) ^ 2) := by
  have key := trace_shift_sq_le T (Y + κ • W) hT h hZ
  have e1 : ∀ X : Matrix I I ℝ,
      ((Y + κ • W) * X).trace = (Y * X).trace + κ * (W * X).trace := by
    intro X
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hYW : (Yᵀ * W).trace = (Y * W).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hW,
      Matrix.trace_mul_comm]
  have hWY : (W * Y).trace = (Y * W).trace := Matrix.trace_mul_comm W Y
  have e3 : ((Y + κ • W)ᵀ * (Y + κ • W)).trace =
      (Yᵀ * Y).trace + 2 * κ * (Y * W).trace + κ ^ 2 * (W * W).trace := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, hW, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hYW,
      hWY]
    ring
  rw [e1, e1, e3] at key
  exact key

/-- **ES3 for a block.** `Y = Σ a_i T^b P_i T^c` and `W = T^(h + 2j)`. -/
theorem comb_trace_shift_energy_sq_le {ι : Type*} [Fintype ι] (T : Matrix I I ℝ)
    (hT : Tᵀ = T) (a : ι → ℝ) (P : ι → Matrix I I ℝ) (b c h j : ℕ) (κ : ℝ)
    (hZ : 0 < (T ^ (2 * h)).trace) :
    ((T ^ (2 * h)).trace * ((∑ i, a i * (P i * T ^ (c + 3 * h + b)).trace) +
            κ * (T ^ (2 * (2 * h) + 2 * j)).trace) -
        (T ^ (2 * (2 * h))).trace * ((∑ i, a i * (P i * T ^ (c + h + b)).trace) +
            κ * (T ^ (2 * h + 2 * j)).trace)) ^ 2 ≤
      ((T ^ (2 * h)).trace * (T ^ (3 * (2 * h))).trace - (T ^ (2 * (2 * h))).trace ^ 2) *
        ((T ^ (2 * h)).trace *
            ((∑ i, ∑ l, a i * a l * ((P i)ᵀ * T ^ (2 * b) * P l * T ^ (2 * c)).trace) +
              2 * κ * (∑ i, a i * (P i * T ^ (c + (h + 2 * j) + b)).trace) +
              κ ^ 2 * (T ^ (2 * h + 4 * j)).trace) -
          ((∑ i, a i * (P i * T ^ (c + h + b)).trace) +
            κ * (T ^ (2 * h + 2 * j)).trace) ^ 2) := by
  have hW : (T ^ (h + 2 * j))ᵀ = T ^ (h + 2 * j) := by rw [Matrix.transpose_pow, hT]
  have key := trace_shift_add_smul_sq_le T (∑ i, a i • (T ^ b * P i * T ^ c)) (T ^ (h + 2 * j))
    hT hW h κ hZ
  rw [comb_block_mul_pow_trace T a P b c (3 * h), comb_block_mul_pow_trace T a P b c h,
    comb_block_transpose_mul_trace T hT a P b c,
    comb_block_mul_pow_trace T a P b c (h + 2 * j), ← pow_add, ← pow_add, ← pow_add] at key
  rw [show h + 2 * j + 3 * h = 2 * (2 * h) + 2 * j by ring,
    show h + 2 * j + h = 2 * h + 2 * j by ring,
    show h + 2 * j + (h + 2 * j) = 2 * h + 4 * j by ring,
    show 4 * h = 2 * (2 * h) by ring, show 6 * h = 3 * (2 * h) by ring] at key
  exact key

end Matrices

/-! ## Part 2. The truncations: ES4 at a truncation -/

/-- **ES4 at a truncation.** -/
theorem poly_hilbertSchmidt_energy_shift (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (w b c L j : ℕ) (hL : 2 * (b + (w + 1) + c) = L) (κ : ℝ) :
    (meanK G R β (2 * L) Ms sl a (3 * (w + 1) + 4 * b + 4 * c) K -
        meanK G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) K +
        (κ * (((gramSlice G Ms R β (K := K)) ^ (2 * L + 2 * j)).trace /
              ((gramSlice G Ms R β (K := K)) ^ (2 * L)).trace) -
          κ * (((gramSlice G Ms R β (K := K)) ^ (L + 2 * j)).trace /
              ((gramSlice G Ms R β (K := K)) ^ L).trace))) ^ 2 ≤
      (((gramSlice G Ms R β (K := K)) ^ L).trace *
          ((gramSlice G Ms R β (K := K)) ^ (3 * L)).trace /
          ((gramSlice G Ms R β (K := K)) ^ (2 * L)).trace ^ 2 - 1) *
        (pairK G R β L Ms sl a (2 * b) (2 * c) K -
          meanK G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) K ^ 2 +
          2 * (κ * (((gramSlice G Ms R β (K := K)) ^ (L + 2 * j)).trace /
              ((gramSlice G Ms R β (K := K)) ^ L).trace)) *
            (meanK G R β (L + 2 * j) Ms sl a ((w + 1) + 2 * b + 2 * c + 2 * j) K -
              meanK G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) K) +
          (κ ^ 2 * (((gramSlice G Ms R β (K := K)) ^ (L + 4 * j)).trace /
              ((gramSlice G Ms R β (K := K)) ^ L).trace) -
            (κ * (((gramSlice G Ms R β (K := K)) ^ (L + 2 * j)).trace /
              ((gramSlice G Ms R β (K := K)) ^ L).trace)) ^ 2)) := by
  subst hL
  have hN1 : NeZero (2 * (b + (w + 1) + c)) := ⟨by omega⟩
  have hN2 : NeZero (2 * (2 * (b + (w + 1) + c))) := ⟨by omega⟩
  have hNu : NeZero (2 * (b + (w + 1) + c) + 2 * j) := ⟨by omega⟩
  have hZ1 : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * (b + (w + 1) + c))).trace := by
    rw [← polyPartition4D_eq_trace_pow' G R hβ (2 * (b + (w + 1) + c)) Ms]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
  have hZ2 : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * (2 * (b + (w + 1) + c)))).trace := by
    rw [← polyPartition4D_eq_trace_pow' G R hβ (2 * (2 * (b + (w + 1) + c))) Ms]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
  have hU1 : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * (b + (w + 1) + c) + 2 * j)).trace := by
    rw [← polyPartition4D_eq_trace_pow' G R hβ (2 * (b + (w + 1) + c) + 2 * j) Ms]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
  have key := comb_trace_shift_energy_sq_le (gramSlice G Ms R β (K := K))
    (gramSlice_transpose G Ms R β) a (fun i ↦ slabProd G Ms R β K (sl i)) b c
    (b + (w + 1) + c) j κ hZ1
  rw [show c + 3 * (b + (w + 1) + c) + b = 3 * (w + 1) + 4 * b + 4 * c by ring,
    show c + (b + (w + 1) + c) + b = (w + 1) + 2 * b + 2 * c by ring,
    show c + (b + (w + 1) + c + 2 * j) + b = (w + 1) + 2 * b + 2 * c + 2 * j by ring] at key
  have hm1 : meanK G R β (2 * (b + (w + 1) + c)) Ms sl a ((w + 1) + 2 * b + 2 * c) K =
      (∑ i, a i * (slabProd G Ms R β K (sl i) *
        (gramSlice G Ms R β (K := K)) ^ ((w + 1) + 2 * b + 2 * c)).trace) /
        ((gramSlice G Ms R β (K := K)) ^ (2 * (b + (w + 1) + c))).trace := by
    unfold meanK
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [meanWord_prod, mul_div_assoc]
  have hm2 : meanK G R β (2 * (2 * (b + (w + 1) + c))) Ms sl a
      (3 * (w + 1) + 4 * b + 4 * c) K =
      (∑ i, a i * (slabProd G Ms R β K (sl i) *
        (gramSlice G Ms R β (K := K)) ^ (3 * (w + 1) + 4 * b + 4 * c)).trace) /
        ((gramSlice G Ms R β (K := K)) ^ (2 * (2 * (b + (w + 1) + c)))).trace := by
    unfold meanK
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [meanWord_prod, mul_div_assoc]
  have hmj : meanK G R β (2 * (b + (w + 1) + c) + 2 * j) Ms sl a
      ((w + 1) + 2 * b + 2 * c + 2 * j) K =
      (∑ i, a i * (slabProd G Ms R β K (sl i) *
        (gramSlice G Ms R β (K := K)) ^ ((w + 1) + 2 * b + 2 * c + 2 * j)).trace) /
        ((gramSlice G Ms R β (K := K)) ^ (2 * (b + (w + 1) + c) + 2 * j)).trace := by
    unfold meanK
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [meanWord_prod, mul_div_assoc]
  have hp : pairK G R β (2 * (b + (w + 1) + c)) Ms sl a (2 * b) (2 * c) K =
      (∑ i, ∑ l, a i * a l * ((slabProd G Ms R β K (sl i))ᵀ *
        (gramSlice G Ms R β (K := K)) ^ (2 * b) * slabProd G Ms R β K (sl l) *
        (gramSlice G Ms R β (K := K)) ^ (2 * c)).trace) /
        ((gramSlice G Ms R β (K := K)) ^ (2 * (b + (w + 1) + c))).trace := by
    unfold pairK
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pairWord_prod, mul_div_assoc]
  rw [hm1, hm2, hp, hmj]
  refine energy_shift_div_form hZ1 hZ2 ?_
  simp only [div_mul_self_of_ne hZ1.ne', div_mul_self_of_ne hZ2.ne',
    div_mul_self_of_ne hU1.ne']
  exact key

/-! ## Part 3. The Wilson measure: ES2 and ES4 -/

/-- The number of plaquettes of the torus is its time extent times that of the extent `1`. -/
lemma card_plaquette_time_one (n : ℕ) [NeZero n] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    (Fintype.card (Plaquette4D (cons4 n Ms)) : ℝ) =
      (n : ℝ) * (Fintype.card (Plaquette4D (cons4 1 Ms)) : ℝ) := by
  rw [card_plaquette4D, card_plaquette4D]
  simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ]
  push_cast
  ring

/-- The constant of the shift on the torus of time extent `n` is the `n`-th power of the one on
the extent `1`. -/
lemma exp_card_time_one (n : ℕ) [NeZero n] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (x : ℝ) :
    Real.exp ((Fintype.card (Plaquette4D (cons4 n Ms)) : ℝ) * x) =
      Real.exp ((Fintype.card (Plaquette4D (cons4 1 Ms)) : ℝ) * x) ^ n := by
  rw [card_plaquette_time_one n Ms, ← Real.exp_nat_mul]
  congr 1
  ring

/-- The traces of the powers of the Gram matrix, with one constant for every time extent. -/
lemma tendsto_gram_pow_trace_one (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) [NeZero n] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [∀ K : ℕ, DecidableEq (SliceMode Ms d K)] :
    Tendsto (fun K : ℕ ↦ ((gramSlice G Ms R β (K := K)) ^ n).trace) atTop
      (𝓝 (Real.exp ((Fintype.card (Plaquette4D (cons4 1 Ms)) : ℝ) * (β * ((d : ℝ) + 1))) ^ n *
        wilsonPartition4D G (charPlaq G R) β (cons4 n Ms))) := by
  have t := tendsto_gram_pow_trace G R hβ n Ms
  rw [exp_card_time_one n Ms] at t
  exact t

/-- **ES2.** The Wilson partition function is sub-multiplicative in an even time extent. -/
theorem wilsonPartition4D_even_add_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (a b n m k : ℕ) [NeZero n] [NeZero m] [NeZero k]
    (hn : 2 * a = n) (hm : 2 * b = m) (hk : n + m = k) :
    wilsonPartition4D G (charPlaq G R) β (cons4 k Ms) ≤
      wilsonPartition4D G (charPlaq G R) β (cons4 n Ms) *
        wilsonPartition4D G (charPlaq G R) β (cons4 m Ms) := by
  classical
  have tn := tendsto_gram_pow_trace_one G R hβ n Ms
  have tm := tendsto_gram_pow_trace_one G R hβ m Ms
  have tk := tendsto_gram_pow_trace_one G R hβ k Ms
  have hK : ∀ K : ℕ, ((gramSlice G Ms R β (K := K)) ^ k).trace ≤
      ((gramSlice G Ms R β (K := K)) ^ n).trace *
        ((gramSlice G Ms R β (K := K)) ^ m).trace := by
    intro K
    have key := trace_pow_even_add_le (gramSlice G Ms R β (K := K))
      (gramSlice_transpose G Ms R β) a b
    rw [hn, hm, hk] at key
    exact key
  have hle := le_of_tendsto_of_tendsto tk (tn.mul tm) (Filter.Eventually.of_forall hK)
  have hq : 0 < Real.exp ((Fintype.card (Plaquette4D (cons4 1 Ms)) : ℝ) *
      (β * ((d : ℝ) + 1))) := Real.exp_pos _
  generalize Real.exp ((Fintype.card (Plaquette4D (cons4 1 Ms)) : ℝ) *
      (β * ((d : ℝ) + 1))) = q at hle hq
  have hqk : q ^ k = q ^ n * q ^ m := by rw [← hk, pow_add]
  have h2 : q ^ k * wilsonPartition4D G (charPlaq G R) β (cons4 k Ms) ≤
      q ^ k * (wilsonPartition4D G (charPlaq G R) β (cons4 n Ms) *
        wilsonPartition4D G (charPlaq G R) β (cons4 m Ms)) := by
    calc q ^ k * wilsonPartition4D G (charPlaq G R) β (cons4 k Ms)
        ≤ q ^ n * wilsonPartition4D G (charPlaq G R) β (cons4 n Ms) *
            (q ^ m * wilsonPartition4D G (charPlaq G R) β (cons4 m Ms)) := hle
      _ = q ^ k * (wilsonPartition4D G (charPlaq G R) β (cons4 n Ms) *
            wilsonPartition4D G (charPlaq G R) β (cons4 m Ms)) := by
          rw [hqk]
          ring
  exact le_of_mul_le_mul_left h2 (pow_pos hq k)

/-- **ES2, second half.** The factor by which `2j` added layers change the partition function
on the circle `2L`, over the same factor on the circle `L`, is at most the exponential of the
axis-0 defect. -/
theorem energy_ratio_le_exp_defect (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (h j L : ℕ) [NeZero L] [NeZero (2 * L)]
    [NeZero (L + 2 * j)] [NeZero (2 * L + 2 * j)] (hL : 2 * h = L) :
    wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
        wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L + 2 * j) Ms) /
        (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms)) ≤
      Real.exp (exactAxis0Defect G R β L Ms) := by
  have hsub := wilsonPartition4D_even_add_le G R hβ Ms h (h + j) L (L + 2 * j)
    (2 * L + 2 * j) hL (by omega) (by omega)
  have h1 := wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 L Ms)
  have h2 := wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 (2 * L) Ms)
  have hj := wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 (L + 2 * j) Ms)
  have hexp : Real.exp (exactAxis0Defect G R β L Ms) =
      wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
        wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) /
        wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) := by
    change Real.exp (2 * Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) -
      Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms))) = _
    rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log h1, Real.exp_log h2]
  rw [hexp]
  refine div_le_of_le_mul_pos (mul_pos h2 hj) ?_
  rw [← mul_assoc, div_mul_self_of_ne h2.ne']
  calc wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
        wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L + 2 * j) Ms)
      ≤ wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
            wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms)) :=
        mul_le_mul_of_nonneg_left hsub h1.le
    _ = wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms) := by ring

/-- **ES4, with the multiplier of the truncation.** -/
theorem wilson_hilbertSchmidt_energy_shift_raw (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (w : ℕ) (hw : ∀ i, (sl i).1.length = w) (b c L j : ℕ) [NeZero L] [NeZero (2 * L)]
    [NeZero (3 * L)] [NeZero (L + 2 * j)] [NeZero (2 * L + 2 * j)] [NeZero (L + 4 * j)]
    (hL : 2 * (b + (w + 1) + c) = L) (s : ℝ) :
    (meanE G R β (2 * L) Ms sl a (3 * (w + 1) + 4 * b + 4 * c) -
        meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) +
        (s * (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L + 2 * j) Ms) /
              wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms)) -
          s * (wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms) /
              wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)))) ^ 2 ≤
      (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (3 * L) Ms) /
          wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) ^ 2 - 1) *
        (pairE G R β L Ms sl a (2 * b) (2 * c) -
          meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) ^ 2 +
          2 * (s * (wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms) /
              wilsonPartition4D G (charPlaq G R) β (cons4 L Ms))) *
            (meanE G R β (L + 2 * j) Ms sl a ((w + 1) + 2 * b + 2 * c + 2 * j) -
              meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c)) +
          (s ^ 2 * (wilsonPartition4D G (charPlaq G R) β (cons4 (L + 4 * j) Ms) /
              wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) -
            (s * (wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms) /
              wilsonPartition4D G (charPlaq G R) β (cons4 L Ms))) ^ 2)) := by
  classical
  have tM1 : Tendsto (fun K : ℕ ↦ meanK G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) K) atTop
      (𝓝 (meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c))) := by
    unfold meanK meanE
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact (tendsto_word_expect G R hβ L Ms
      (word := meanWord sl i ((w + 1) + 2 * b + 2 * c))
      ((meanWord_length sl hw i _).trans (by omega))).const_mul (a i)
  have tM2 : Tendsto
      (fun K : ℕ ↦ meanK G R β (2 * L) Ms sl a (3 * (w + 1) + 4 * b + 4 * c) K) atTop
      (𝓝 (meanE G R β (2 * L) Ms sl a (3 * (w + 1) + 4 * b + 4 * c))) := by
    unfold meanK meanE
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact (tendsto_word_expect G R hβ (2 * L) Ms
      (word := meanWord sl i (3 * (w + 1) + 4 * b + 4 * c))
      ((meanWord_length sl hw i _).trans (by omega))).const_mul (a i)
  have tMj : Tendsto
      (fun K : ℕ ↦ meanK G R β (L + 2 * j) Ms sl a ((w + 1) + 2 * b + 2 * c + 2 * j) K) atTop
      (𝓝 (meanE G R β (L + 2 * j) Ms sl a ((w + 1) + 2 * b + 2 * c + 2 * j))) := by
    unfold meanK meanE
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact (tendsto_word_expect G R hβ (L + 2 * j) Ms
      (word := meanWord sl i ((w + 1) + 2 * b + 2 * c + 2 * j))
      ((meanWord_length sl hw i _).trans (by omega))).const_mul (a i)
  have tP : Tendsto (fun K : ℕ ↦ pairK G R β L Ms sl a (2 * b) (2 * c) K) atTop
      (𝓝 (pairE G R β L Ms sl a (2 * b) (2 * c))) := by
    unfold pairK pairE
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun l _ ↦ ?_
    exact (tendsto_word_expect G R hβ L Ms (word := pairWord sl i l (2 * b) (2 * c))
      ((pairWord_length sl hw i l _ _).trans (by omega))).const_mul (a i * a l)
  have t1 := tendsto_gram_pow_trace_one G R hβ L Ms
  have t2 := tendsto_gram_pow_trace_one G R hβ (2 * L) Ms
  have t3 := tendsto_gram_pow_trace_one G R hβ (3 * L) Ms
  have tU1 := tendsto_gram_pow_trace_one G R hβ (L + 2 * j) Ms
  have tU2 := tendsto_gram_pow_trace_one G R hβ (2 * L + 2 * j) Ms
  have tUU := tendsto_gram_pow_trace_one G R hβ (L + 4 * j) Ms
  have hq : 0 < Real.exp ((Fintype.card (Plaquette4D (cons4 1 Ms)) : ℝ) *
      (β * ((d : ℝ) + 1))) := Real.exp_pos _
  have hW1 := wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 L Ms)
  have hW2 := wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 (2 * L) Ms)
  generalize Real.exp ((Fintype.card (Plaquette4D (cons4 1 Ms)) : ℝ) *
      (β * ((d : ℝ) + 1))) = q at t1 t2 t3 tU1 tU2 tUU hq
  have hq1 : q ^ (L + 2 * j) = q ^ L * q ^ (2 * j) := pow_add q L (2 * j)
  have hq2 : q ^ (2 * L + 2 * j) = q ^ (2 * L) * q ^ (2 * j) := pow_add q (2 * L) (2 * j)
  have hq4 : q ^ (L + 4 * j) = q ^ L * q ^ (2 * j) * q ^ (2 * j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  rw [hq1] at tU1
  rw [hq2] at tU2
  rw [hq4] at tUU
  have hx : 0 < q ^ L := pow_pos hq L
  have hx2 : 0 < q ^ (2 * L) := pow_pos hq (2 * L)
  have hy : 0 < q ^ (2 * j) := pow_pos hq (2 * j)
  have ne1 : q ^ L * wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) ≠ 0 :=
    (mul_pos hx hW1).ne'
  have ne2 : q ^ (2 * L) * wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) ≠ 0 :=
    (mul_pos hx2 hW2).ne'
  have tA := (tU1.div t1 ne1).const_mul (s / q ^ (2 * j))
  rw [scale_ratio hx hy hW1] at tA
  have tB := (tU2.div t2 ne2).const_mul (s / q ^ (2 * j))
  rw [scale_ratio hx2 hy hW2] at tB
  have tC := (tUU.div t1 ne1).const_mul ((s / q ^ (2 * j)) ^ 2)
  rw [scale_ratio_sq hx hy hW1] at tC
  have hne : (q ^ (2 * L) * wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms)) ^ 2 ≠ 0 :=
    (pow_pos (mul_pos hx2 hW2) 2).ne'
  have tF := ((t1.mul t3).div (t2.pow 2) hne).sub_const 1
  rw [pow_ratio_cancel hq hW2 L] at tF
  refine le_of_tendsto_of_tendsto (((tM2.sub tM1).add (tB.sub tA)).pow 2)
    (tF.mul (((tP.sub (tM1.pow 2)).add ((tA.const_mul 2).mul (tMj.sub tM1))).add
      (tC.sub (tA.pow 2))))
    (Filter.Eventually.of_forall fun K ↦ ?_)
  exact poly_hilbertSchmidt_energy_shift G R hβ Ms sl a w b c L j hL (s / q ^ (2 * j))

/-- **ES4.** At the Wilson measure of `charPlaq G R`, every `β ≥ 0`, every spatial box: HS3
with a multiple `t` of the weight of `2j` added layers. -/
theorem wilson_hilbertSchmidt_energy_shift (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (w : ℕ) (hw : ∀ i, (sl i).1.length = w) (b c L j : ℕ) [NeZero L] [NeZero (2 * L)]
    [NeZero (3 * L)] [NeZero (L + 2 * j)] [NeZero (2 * L + 2 * j)] [NeZero (L + 4 * j)]
    (hL : 2 * (b + (w + 1) + c) = L) (t : ℝ) :
    (meanE G R β (2 * L) Ms sl a (3 * (w + 1) + 4 * b + 4 * c) -
        meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) +
        t * (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
            wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L + 2 * j) Ms) /
            (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) *
              wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms)) - 1)) ^ 2 ≤
      (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (3 * L) Ms) /
          wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) ^ 2 - 1) *
        (pairE G R β L Ms sl a (2 * b) (2 * c) -
          meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) ^ 2 +
          2 * t * (meanE G R β (L + 2 * j) Ms sl a ((w + 1) + 2 * b + 2 * c + 2 * j) -
            meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c)) +
          t ^ 2 * (wilsonPartition4D G (charPlaq G R) β (cons4 (L + 4 * j) Ms) *
            wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) /
            wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms) ^ 2 - 1)) :=
  energy_form_normalize
    (wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 L Ms))
    (wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 (L + 2 * j) Ms))
    (wilson_hilbertSchmidt_energy_shift_raw G R hβ Ms sl a w hw b c L j hL
      (t * (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) /
        wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms))))

/-! ## Part 4. The slope of the swap defect with the added-layer weight taken out (ES5) -/

/-- **ES5.** For `β > 0`, a side `2N`, gaps `b + 2 + c = N`, any `j` and `t ≥ 0`: `β` times the
slope of the swap defect is at most `4N` times (`t` times `exp(defect) - 1`, plus the square
root of the purity factor times the reflected covariance of the layer with `t` times the weight
of `2j` added layers taken out). One-sided. -/
theorem mul_defectSlope_le_energy_split (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] [NeZero (3 * (2 * N))]
    (b c j : ℕ) [NeZero (2 * N + 2 * j)] [NeZero (2 * (2 * N) + 2 * j)]
    [NeZero (2 * N + 4 * j)] (hN : b + 2 + c = N) {t : ℝ} (ht : 0 ≤ t) :
    β * defectSlope (charPlaq G R) β (2 * N) ≤
      4 * (N : ℝ) * (t * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1) +
        Real.sqrt ((wilsonPartition4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) *
            wilsonPartition4D G (charPlaq G R) β (cons4 (3 * (2 * N)) (slice4 N)) /
            wilsonPartition4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N)) ^ 2 - 1) *
          (pairE G R β (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) (2 * b) (2 * c) -
            meanE G R β (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * b + 2 * c) ^ 2 +
            2 * t * (meanE G R β (2 * N + 2 * j) (slice4 N) layerSlab (fun _ ↦ 1)
                ((1 + 1) + 2 * b + 2 * c + 2 * j) -
              meanE G R β (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * b + 2 * c)) +
            t ^ 2 * (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * N + 4 * j) (slice4 N)) *
              wilsonPartition4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) /
              wilsonPartition4D G (charPlaq G R) β (cons4 (2 * N + 2 * j) (slice4 N)) ^ 2 -
              1)))) := by
  have hL : 2 * (b + (1 + 1) + c) = 2 * N := by omega
  have hslope : defectSlope (charPlaq G R) β (2 * N) =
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
  have hES := wilson_hilbertSchmidt_energy_shift G R hβ.le (slice4 N) layerSlab (fun _ ↦ 1) 1
    layerSlab_length b c (2 * N) j hL t
  have hρ := energy_ratio_le_exp_defect G R hβ.le (slice4 N) N j (2 * N) rfl
  rw [← (kernel_box_facts G R hβ.le N).1] at hρ
  have hE1 := mul_expect_plaqSum_eq_layer G R hβ.le (slice4 N) ((1 + 1) + 2 * b + 2 * c)
    (2 * N) (by omega)
  have hE2 := mul_expect_plaqSum_eq_layer G R hβ.le (slice4 N)
    (3 * (1 + 1) + 4 * b + 4 * c) (2 * (2 * N)) (by omega)
  have hcard := card_plaquette_time_mul 2 (2 * N) (slice4 N)
  refine split_slope_real (dd := (d : ℝ) + 1)
    (c1 := (Fintype.card (Plaquette4D (cons4 (2 * N) (slice4 N))) : ℝ))
    (c2 := (Fintype.card (Plaquette4D (cons4 (2 * (2 * N)) (slice4 N))) : ℝ))
    hslope ?_ ?_ ?_ hES hρ ht (Nat.cast_nonneg N)
  · rw [hE1, Nat.cast_mul, Nat.cast_ofNat]
  · rw [hE2, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  · rw [hcard, Nat.cast_ofNat]

end

end Aperanton.HilbertSchmidtEnergySplit4D
