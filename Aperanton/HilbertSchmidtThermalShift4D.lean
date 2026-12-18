/-
  Aperanton/HilbertSchmidtThermalShift4D.lean -- THE SHIFT OF A MEAN BETWEEN THE TIME EXTENTS L AND
  2L, SQUARED, IS AT MOST Z(L) Z(3L) / Z(2L)^2 - 1 TIMES A REFLECTED COVARIANCE ON THE CIRCLE L
  (HS1 TO HS3).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DJ (staked before this module, commit 0e65753a54).  2026-12-05.

  `Z(n)` is the partition function of the torus `cons4 n Ms` (time extent `n`, the same spatial
  sides).  A slab is a monomial of the plaquette variables of `w + 1` consecutive slices, of both
  kinds (`WordVarianceCluster4D`); `meanE` is the Wilson expectation of a finite combination of
  slabs, `pairE` the expectation of the product of the combination with its own mirror image.

    HS1 `trace_shift_sq_le`: finite real matrices.  For a symmetric `T`, ANY square `Y`, `h : ℕ`
        and `0 < tr (T ^ (2h))`:
        `(tr(T^(2h)) tr(Y T^(3h)) - tr(T^(4h)) tr(Y T^h))^2 ≤
          (tr(T^(2h)) tr(T^(6h)) - tr(T^(4h))^2) (tr(T^(2h)) tr(Yᵀ Y) - tr(Y T^h)^2)`.
        One use of the Cauchy-Schwarz inequality of the trace form
        (`TransferPositiveCoupling4D.frobenius_trace_cs`).  No positivity of `T` is used.
        `comb_trace_shift_sq_le` is HS1 for `Y = Σ a_i T^b P_i T^c`.
    HS2 `poly_hilbertSchmidt_shift`: at every truncation of the kernel's polynomial model, for a
        finite combination of slabs and `L = 2 (b + (w + 1) + c)`:
        `(meanK(2L) - meanK(L))^2 ≤
          (tr(G^L) tr(G^(3L)) / tr(G^(2L))^2 - 1) (pairK(L; 2b, 2c) - meanK(L)^2)`.
    HS3 `wilson_hilbertSchmidt_shift`: the same at the Wilson measure of `charPlaq G R`, at every
        `β ≥ 0`, for slabs of one width `w`:
        `(meanE(2L) - meanE(L))^2 ≤ (Z(L) Z(3L) / Z(2L)^2 - 1) (pairE(L; 2b, 2c) - meanE(L)^2)`.

  WHAT THIS IS NOT.  No bound of the reflected covariance `pairE - meanE^2`: the right side still
  holds it.  No statement about the swap defect or its slope: that corollary and its weld are a
  second module.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.WordVarianceCluster4D
import Aperanton.TransferPositiveCoupling4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.HilbertSchmidtThermalShift4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WilsonSlabCluster4D Aperanton.WordVarianceCluster4D
open Aperanton.TransferPositiveCoupling4D (frobenius_trace_cs)

noncomputable section

/-! ## Part 0. Three facts about real numbers -/

/-- A quotient times its divisor. -/
lemma div_mul_self_of_ne {x y : ℝ} (hy : y ≠ 0) : x / y * y = x := by
  rw [div_mul_eq_mul_div, mul_div_assoc, div_self hy, mul_one]

/-- The inequality of HS1 after the division by the two traces. -/
lemma shift_div_form {z1 z2 z3 m1 m2 p : ℝ} (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hk : (z1 * (m2 * z2) - z2 * (m1 * z1)) ^ 2 ≤
      (z1 * z3 - z2 ^ 2) * (z1 * (p * z1) - (m1 * z1) ^ 2)) :
    (m2 - m1) ^ 2 ≤ (z1 * z3 / z2 ^ 2 - 1) * (p - m1 ^ 2) := by
  have h12 : 0 < (z1 * z2) ^ 2 := pow_pos (mul_pos hz1 hz2) 2
  have hc : z1 * z3 / z2 ^ 2 * z2 ^ 2 = z1 * z3 := div_mul_self_of_ne (pow_pos hz2 2).ne'
  have e1 : (z1 * z3 / z2 ^ 2 - 1) * (p - m1 ^ 2) * (z1 * z2) ^ 2 =
      (z1 * z3 - z2 ^ 2) * (z1 * (p * z1) - (m1 * z1) ^ 2) := by
    calc (z1 * z3 / z2 ^ 2 - 1) * (p - m1 ^ 2) * (z1 * z2) ^ 2
        = (z1 * z3 / z2 ^ 2 * z2 ^ 2 - z2 ^ 2) * ((p - m1 ^ 2) * z1 ^ 2) := by ring
      _ = (z1 * z3 - z2 ^ 2) * ((p - m1 ^ 2) * z1 ^ 2) := by rw [hc]
      _ = (z1 * z3 - z2 ^ 2) * (z1 * (p * z1) - (m1 * z1) ^ 2) := by ring
  have e2 : (m2 - m1) ^ 2 * (z1 * z2) ^ 2 = (z1 * (m2 * z2) - z2 * (m1 * z1)) ^ 2 := by ring
  have h3 : (m2 - m1) ^ 2 * (z1 * z2) ^ 2 ≤
      (z1 * z3 / z2 ^ 2 - 1) * (p - m1 ^ 2) * (z1 * z2) ^ 2 := by
    rw [e1, e2]
    exact hk
  exact le_of_mul_le_mul_right h3 h12

/-- The constants of the shift of the three truncated partition functions cancel. -/
lemma exp_ratio_cancel {E W1 W2 W3 : ℝ} (hE : 0 < E) (hW2 : 0 < W2) :
    E * W1 * (E ^ 3 * W3) / (E ^ 2 * W2) ^ 2 - 1 = W1 * W3 / W2 ^ 2 - 1 := by
  have h1 : (E ^ 2 * W2) ^ 2 ≠ 0 := (pow_pos (mul_pos (pow_pos hE 2) hW2) 2).ne'
  have h2 : W2 ^ 2 ≠ 0 := (pow_pos hW2 2).ne'
  have h : E * W1 * (E ^ 3 * W3) / (E ^ 2 * W2) ^ 2 = W1 * W3 / W2 ^ 2 := by
    rw [div_eq_div_iff h1 h2]
    ring
  rw [h]

/-! ## Part 1. Finite matrices (HS1) -/

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **HS1.** For a symmetric `T` and any `Y`: the squared difference of the two normalised
traces of `Y` against `T ^ (3h)` and `T ^ h`, in the form cleared of denominators. -/
theorem trace_shift_sq_le (T Y : Matrix I I ℝ) (hT : Tᵀ = T) (h : ℕ)
    (hZ : 0 < (T ^ (2 * h)).trace) :
    ((T ^ (2 * h)).trace * (Y * T ^ (3 * h)).trace -
        (T ^ (4 * h)).trace * (Y * T ^ h).trace) ^ 2 ≤
      ((T ^ (2 * h)).trace * (T ^ (6 * h)).trace - (T ^ (4 * h)).trace ^ 2) *
        ((T ^ (2 * h)).trace * (Yᵀ * Y).trace - (Y * T ^ h).trace ^ 2) := by
  have hpowT : ∀ k : ℕ, (T ^ k)ᵀ = T ^ k := fun k ↦ by rw [Matrix.transpose_pow, hT]
  generalize hz1 : (T ^ (2 * h)).trace = z1
  generalize hz2 : (T ^ (4 * h)).trace = z2
  generalize hz3 : (T ^ (6 * h)).trace = z3
  generalize hn1 : (Y * T ^ h).trace = n1
  generalize hn2 : (Y * T ^ (3 * h)).trace = n2
  generalize hc : (Yᵀ * Y).trace = c
  have hz1pos : 0 < z1 := hz1 ▸ hZ
  have hA : (T ^ (3 * h) * Y).trace = n2 := (Matrix.trace_mul_comm _ _).trans hn2
  have hB : (T ^ h * Y).trace = n1 := (Matrix.trace_mul_comm _ _).trans hn1
  have hAB : (T ^ (3 * h) * T ^ h).trace = z2 := by
    rw [← pow_add, show 3 * h + h = 4 * h by ring]
    exact hz2
  have hBA : (T ^ h * T ^ (3 * h)).trace = z2 := by
    rw [← pow_add, show h + 3 * h = 4 * h by ring]
    exact hz2
  have hBB : (T ^ h * T ^ h).trace = z1 := by
    rw [← pow_add, show h + h = 2 * h by ring]
    exact hz1
  have hAA : (T ^ (3 * h) * T ^ (3 * h)).trace = z3 := by
    rw [← pow_add, show 3 * h + 3 * h = 6 * h by ring]
    exact hz3
  have hYB : (Yᵀ * T ^ h).trace = n1 := by
    have e : Yᵀ * T ^ h = (T ^ h * Y)ᵀ := by rw [Matrix.transpose_mul, hpowT]
    rw [e, Matrix.trace_transpose]
    exact hB
  have hET : (z1 • T ^ (3 * h) - z2 • T ^ h)ᵀ = z1 • T ^ (3 * h) - z2 • T ^ h := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, hpowT, hpowT]
  have hXT : (z1 • Y - n1 • T ^ h)ᵀ = z1 • Yᵀ - n1 • T ^ h := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, hpowT]
  have e1 : ((z1 • T ^ (3 * h) - z2 • T ^ h) * (z1 • Y - n1 • T ^ h)).trace =
      z1 * (z1 * n2 - z2 * n1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hA, hB, hAB, hBB]
    ring
  have e2 : ((z1 • T ^ (3 * h) - z2 • T ^ h) * (z1 • T ^ (3 * h) - z2 • T ^ h)).trace =
      z1 * (z1 * z3 - z2 ^ 2) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hAA, hAB, hBA, hBB]
    ring
  have e3 : ((z1 • Y - n1 • T ^ h)ᵀ * (z1 • Y - n1 • T ^ h)).trace =
      z1 * (z1 * c - n1 ^ 2) := by
    rw [hXT]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hc, hYB, hB, hBB]
    ring
  have hcs := frobenius_trace_cs (z1 • T ^ (3 * h) - z2 • T ^ h) (z1 • Y - n1 • T ^ h)
  rw [hET, e1, e2, e3] at hcs
  have h2 : z1 ^ 2 * (z1 * n2 - z2 * n1) ^ 2 ≤
      z1 ^ 2 * ((z1 * z3 - z2 ^ 2) * (z1 * c - n1 ^ 2)) := by
    calc z1 ^ 2 * (z1 * n2 - z2 * n1) ^ 2 = (z1 * (z1 * n2 - z2 * n1)) ^ 2 := by ring
      _ ≤ z1 * (z1 * z3 - z2 ^ 2) * (z1 * (z1 * c - n1 ^ 2)) := hcs
      _ = z1 ^ 2 * ((z1 * z3 - z2 ^ 2) * (z1 * c - n1 ^ 2)) := by ring
  exact le_of_mul_le_mul_left h2 (pow_pos hz1pos 2)

omit [DecidableEq I] in
/-- The trace of a product of two combinations. -/
lemma trace_comb_mul_comb_plain {ι : Type*} [Fintype ι] (a : ι → ℝ) (A B : ι → Matrix I I ℝ) :
    ((∑ i, a i • A i) * (∑ j, a j • B j)).trace =
      ∑ i, ∑ j, a i * a j * (A i * B j).trace := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, mul_assoc]

/-- The trace of a block `Σ a_i T^b P_i T^c` against a power of `T`. -/
lemma comb_block_mul_pow_trace {ι : Type*} [Fintype ι] (T : Matrix I I ℝ) (a : ι → ℝ)
    (P : ι → Matrix I I ℝ) (b c n : ℕ) :
    ((∑ i, a i • (T ^ b * P i * T ^ c)) * T ^ n).trace =
      ∑ i, a i * (P i * T ^ (c + n + b)).trace := by
  rw [trace_comb_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  calc (T ^ b * P i * T ^ c * T ^ n).trace
      = (T ^ b * (P i * T ^ c * T ^ n)).trace := by simp only [Matrix.mul_assoc]
    _ = (P i * T ^ c * T ^ n * T ^ b).trace := Matrix.trace_mul_comm _ _
    _ = (P i * T ^ (c + n + b)).trace := by
        rw [pow_add, pow_add]
        simp only [Matrix.mul_assoc]

/-- The trace of the transpose of a block `Σ a_i T^b P_i T^c` times the block, `T` symmetric. -/
lemma comb_block_transpose_mul_trace {ι : Type*} [Fintype ι] (T : Matrix I I ℝ) (hT : Tᵀ = T)
    (a : ι → ℝ) (P : ι → Matrix I I ℝ) (b c : ℕ) :
    ((∑ i, a i • (T ^ b * P i * T ^ c))ᵀ * (∑ i, a i • (T ^ b * P i * T ^ c))).trace =
      ∑ i, ∑ j, a i * a j * ((P i)ᵀ * T ^ (2 * b) * P j * T ^ (2 * c)).trace := by
  have hpowT : ∀ k : ℕ, (T ^ k)ᵀ = T ^ k := fun k ↦ by rw [Matrix.transpose_pow, hT]
  have hYT : (∑ i, a i • (T ^ b * P i * T ^ c))ᵀ = ∑ i, a i • (T ^ c * (P i)ᵀ * T ^ b) := by
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, hpowT, hpowT,
      ← Matrix.mul_assoc]
  rw [hYT, trace_comb_mul_comb_plain]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  calc (T ^ c * (P i)ᵀ * T ^ b * (T ^ b * P j * T ^ c)).trace
      = (T ^ c * ((P i)ᵀ * T ^ b * T ^ b * P j * T ^ c)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((P i)ᵀ * T ^ b * T ^ b * P j * T ^ c * T ^ c).trace := Matrix.trace_mul_comm _ _
    _ = ((P i)ᵀ * T ^ (2 * b) * P j * T ^ (2 * c)).trace := by
        rw [two_mul, two_mul, pow_add, pow_add]
        simp only [Matrix.mul_assoc]

/-- **HS1 for a block.** `Y = Σ a_i T^b P_i T^c`: the three traces of `Y` are sums over the
members of the combination. -/
theorem comb_trace_shift_sq_le {ι : Type*} [Fintype ι] (T : Matrix I I ℝ) (hT : Tᵀ = T)
    (a : ι → ℝ) (P : ι → Matrix I I ℝ) (b c h : ℕ) (hZ : 0 < (T ^ (2 * h)).trace) :
    ((T ^ (2 * h)).trace * (∑ i, a i * (P i * T ^ (c + 3 * h + b)).trace) -
        (T ^ (4 * h)).trace * (∑ i, a i * (P i * T ^ (c + h + b)).trace)) ^ 2 ≤
      ((T ^ (2 * h)).trace * (T ^ (6 * h)).trace - (T ^ (4 * h)).trace ^ 2) *
        ((T ^ (2 * h)).trace *
            (∑ i, ∑ j, a i * a j * ((P i)ᵀ * T ^ (2 * b) * P j * T ^ (2 * c)).trace) -
          (∑ i, a i * (P i * T ^ (c + h + b)).trace) ^ 2) := by
  have key := trace_shift_sq_le T (∑ i, a i • (T ^ b * P i * T ^ c)) hT h hZ
  rw [comb_block_mul_pow_trace T a P b c (3 * h), comb_block_mul_pow_trace T a P b c h,
    comb_block_transpose_mul_trace T hT a P b c] at key
  exact key

end Matrices

/-! ## Part 2. The truncations of the kernel's polynomial model (HS2) -/

/-- The product of the step matrices of the word of a slab. -/
def slabProd (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    [DecidableEq (SliceMode Ms d K)] (s : SlabTail Ms × (Plaquette3D Ms → ℕ)) :
    Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  ((slabWord s.1 s.2).map (stepMat G Ms R β K)).prod

/-- The transfer matrix of the polynomial model is symmetric. -/
lemma gramSlice_transpose (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) :
    (gramSlice G Ms R β (K := K))ᵀ = gramSlice G Ms R β (K := K) := by
  have h := gramSlice_isHermitian G Ms R β (K := K)
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- The word of the mean: the slab, then a power of the Gram matrix. -/
lemma meanWord_prod (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    [DecidableEq (SliceMode Ms d K)] {ι : Type*}
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (i : ι) (s : ℕ) :
    ((meanWord sl i s).map (stepMat G Ms R β K)).prod =
      slabProd G Ms R β K (sl i) * (gramSlice G Ms R β (K := K)) ^ s := by
  unfold meanWord slabProd
  simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    stepMat_zero]

/-- The word of the reflected pair: the transposed slab, a power of the Gram matrix, the slab,
a power of the Gram matrix. -/
lemma pairWord_prod (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    [DecidableEq (SliceMode Ms d K)] {ι : Type*}
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (i j : ι) (x y : ℕ) :
    ((pairWord sl i j x y).map (stepMat G Ms R β K)).prod =
      (slabProd G Ms R β K (sl i))ᵀ * (gramSlice G Ms R β (K := K)) ^ x *
        slabProd G Ms R β K (sl j) * (gramSlice G Ms R β (K := K)) ^ y := by
  unfold pairWord slabProd
  simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    stepMat_zero]
  rw [slabWord_prod_reflSlab G Ms R β K (sl i).1 (sl i).2]

/-- **HS2.** At every truncation of the polynomial model: the squared difference of the means
of a combination of slabs on the circles `2L` and `L` is at most the purity deficit of the
truncated transfer matrix times the reflected covariance on the circle `L`. -/
theorem poly_hilbertSchmidt_shift (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (w b c L : ℕ) (hL : 2 * (b + (w + 1) + c) = L) :
    (meanK G R β (2 * L) Ms sl a (3 * (w + 1) + 4 * b + 4 * c) K -
        meanK G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) K) ^ 2 ≤
      (((gramSlice G Ms R β (K := K)) ^ L).trace *
          ((gramSlice G Ms R β (K := K)) ^ (3 * L)).trace /
          ((gramSlice G Ms R β (K := K)) ^ (2 * L)).trace ^ 2 - 1) *
        (pairK G R β L Ms sl a (2 * b) (2 * c) K -
          meanK G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) K ^ 2) := by
  subst hL
  have hN1 : NeZero (2 * (b + (w + 1) + c)) := ⟨by omega⟩
  have hN2 : NeZero (2 * (2 * (b + (w + 1) + c))) := ⟨by omega⟩
  have hZ1 : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * (b + (w + 1) + c))).trace := by
    rw [← polyPartition4D_eq_trace_pow' G R hβ (2 * (b + (w + 1) + c)) Ms]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
  have hZ2 : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * (2 * (b + (w + 1) + c)))).trace := by
    rw [← polyPartition4D_eq_trace_pow' G R hβ (2 * (2 * (b + (w + 1) + c))) Ms]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 _ Ms))
  have key := comb_trace_shift_sq_le (gramSlice G Ms R β (K := K))
    (gramSlice_transpose G Ms R β) a (fun i ↦ slabProd G Ms R β K (sl i)) b c
    (b + (w + 1) + c) hZ1
  rw [show 4 * (b + (w + 1) + c) = 2 * (2 * (b + (w + 1) + c)) by ring,
    show 6 * (b + (w + 1) + c) = 3 * (2 * (b + (w + 1) + c)) by ring,
    show c + 3 * (b + (w + 1) + c) + b = 3 * (w + 1) + 4 * b + 4 * c by ring,
    show c + (b + (w + 1) + c) + b = (w + 1) + 2 * b + 2 * c by ring] at key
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
  have hp : pairK G R β (2 * (b + (w + 1) + c)) Ms sl a (2 * b) (2 * c) K =
      (∑ i, ∑ j, a i * a j * ((slabProd G Ms R β K (sl i))ᵀ *
        (gramSlice G Ms R β (K := K)) ^ (2 * b) * slabProd G Ms R β K (sl j) *
        (gramSlice G Ms R β (K := K)) ^ (2 * c)).trace) /
        ((gramSlice G Ms R β (K := K)) ^ (2 * (b + (w + 1) + c))).trace := by
    unfold pairK
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pairWord_prod, mul_div_assoc]
  rw [hm1, hm2, hp]
  refine shift_div_form hZ1 hZ2 ?_
  rw [div_mul_self_of_ne hZ2.ne', div_mul_self_of_ne hZ1.ne', div_mul_self_of_ne hZ1.ne']
  exact key

/-! ## Part 3. The Wilson measure (HS3) -/

/-- The traces of the powers of the Gram matrix tend to the Wilson partition function times the
constant of the shift. -/
lemma tendsto_gram_pow_trace (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [∀ K : ℕ, DecidableEq (SliceMode Ms d K)] :
    Tendsto (fun K : ℕ ↦ ((gramSlice G Ms R β (K := K)) ^ n).trace) atTop
      (𝓝 (Real.exp ((Fintype.card (Plaquette4D (cons4 n Ms)) : ℝ) * (β * ((d : ℝ) + 1))) *
        wilsonPartition4D G (charPlaq G R) β (cons4 n Ms))) :=
  (tendsto_polyPartition4D G R hβ (cons4 n Ms)).congr fun _ ↦
    polyPartition4D_eq_trace_pow' G R hβ n Ms

/-- The number of plaquettes of the torus is linear in its time extent. -/
lemma card_plaquette_time_mul (n L : ℕ) [NeZero L] [NeZero (n * L)] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] :
    (Fintype.card (Plaquette4D (cons4 (n * L) Ms)) : ℝ) =
      (n : ℝ) * (Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) := by
  rw [card_plaquette4D, card_plaquette4D]
  simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ]
  push_cast
  ring

/-- The constant of the shift on the torus of time extent `n L` is a power of the one on `L`. -/
lemma exp_card_time_mul (n L : ℕ) [NeZero L] [NeZero (n * L)] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (x : ℝ) :
    Real.exp ((Fintype.card (Plaquette4D (cons4 (n * L) Ms)) : ℝ) * x) =
      Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * x) ^ n := by
  rw [card_plaquette_time_mul n L Ms, ← Real.exp_nat_mul]
  congr 1
  ring

/-- **HS3.** At the Wilson measure of `charPlaq G R`, every `β ≥ 0`, every spatial box: for a
finite combination of slabs of one width `w`, gaps `b`, `c` and `L = 2 (b + (w + 1) + c)`, the
squared difference of its means on the circles `2L` and `L` is at most
`Z(L) Z(3L) / Z(2L)^2 - 1` times its reflected covariance on the circle `L`. -/
theorem wilson_hilbertSchmidt_shift (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (w : ℕ) (hw : ∀ i, (sl i).1.length = w) (b c L : ℕ) [NeZero L] [NeZero (2 * L)]
    [NeZero (3 * L)] (hL : 2 * (b + (w + 1) + c) = L) :
    (meanE G R β (2 * L) Ms sl a (3 * (w + 1) + 4 * b + 4 * c) -
        meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c)) ^ 2 ≤
      (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (3 * L) Ms) /
          wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) ^ 2 - 1) *
        (pairE G R β L Ms sl a (2 * b) (2 * c) -
          meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) ^ 2) := by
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
  have tP : Tendsto (fun K : ℕ ↦ pairK G R β L Ms sl a (2 * b) (2 * c) K) atTop
      (𝓝 (pairE G R β L Ms sl a (2 * b) (2 * c))) := by
    unfold pairK pairE
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    exact (tendsto_word_expect G R hβ L Ms (word := pairWord sl i j (2 * b) (2 * c))
      ((pairWord_length sl hw i j _ _).trans (by omega))).const_mul (a i * a j)
  have t1 := tendsto_gram_pow_trace G R hβ L Ms
  have t2 := tendsto_gram_pow_trace G R hβ (2 * L) Ms
  have t3 := tendsto_gram_pow_trace G R hβ (3 * L) Ms
  rw [exp_card_time_mul 2 L Ms] at t2
  rw [exp_card_time_mul 3 L Ms] at t3
  have hE : 0 < Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) *
      (β * ((d : ℝ) + 1))) := Real.exp_pos _
  have hW2 : 0 < wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) :=
    wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 (2 * L) Ms)
  have hne : (Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) *
      (β * ((d : ℝ) + 1))) ^ 2 *
      wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms)) ^ 2 ≠ 0 :=
    (pow_pos (mul_pos (pow_pos hE 2) hW2) 2).ne'
  have tF := ((t1.mul t3).div (t2.pow 2) hne).sub_const 1
  rw [exp_ratio_cancel hE hW2] at tF
  refine le_of_tendsto_of_tendsto ((tM2.sub tM1).pow 2) (tF.mul (tP.sub (tM1.pow 2)))
    (Filter.Eventually.of_forall fun K ↦ ?_)
  exact poly_hilbertSchmidt_shift G R hβ Ms sl a w b c L hL

end

end Aperanton.HilbertSchmidtThermalShift4D
